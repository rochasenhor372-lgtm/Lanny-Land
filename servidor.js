'use strict';
// ===== Lanny Land: servidor de contas e salvamento de progresso =====
// Node.js >= 22.5, sem dependências (banco SQLite embutido no Node: node:sqlite; hash scrypt: node:crypto).
// Uso:  node --no-warnings servidor.js     (variáveis opcionais abaixo)
//   PORTA=3000  BANCO=./dados/lannyland.db  HTML=./publico/index.html  ORIGENS=*  PROXY=1 (atrás de proxy/HTTPS)
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const { DatabaseSync } = require('node:sqlite');

const PORTA = Number(process.env.PORTA || process.env.PORT) || 3000;
const BANCO = process.env.BANCO || path.join(__dirname, 'dados', 'lannyland.db');
const HTML = process.env.HTML || path.join(__dirname, 'publico', 'index.html');
const ORIGENS = (process.env.ORIGENS || '*').split(',').map(s => s.trim()).filter(Boolean);
const CONFIAR_PROXY = process.env.PROXY === '1';

// ---------- regras ----------
const NICK_RE = /^[\p{L}\p{N}_.-]{3,16}$/u;
const SENHA_MIN = 6, SENHA_MAX = 72;
const SESSAO_DIAS = 90, SESSOES_MAX = 10;
const CORPO_MAX = 256 * 1024;
const TENTATIVAS_MAX = 8, JANELA_MS = 10 * 60 * 1000;                    // limite de tentativas de login/cadastro
// Moedas só podem subir de forma plausível entre dois salvamentos (o cliente calcula os ganhos; o servidor limita abusos).
const LIMITES = {
  moedas:   {base: 3000, porMinuto: 400},                                // Moedas Doces
  cupcakes: {base: 300,  porMinuto: 60},
  teto: 999999999,
  andarPorMinuto: 6, andarBase: 6, andarMax: 9999
};
const CHAVES = ['lannyland.moedas.v1', 'lannyland.cupcakes.v1', 'lannyland.skins.v1', 'lannyland.compras.v1', 'lannyland.codigos.v1',
  'lannyland.personagem', 'lannyland.musica', 'lannyland.qualidade.v1', 'lannyland.progresso.v1'];

// ---------- banco ----------
fs.mkdirSync(path.dirname(BANCO), { recursive: true });
const db = new DatabaseSync(BANCO);
db.exec(`
PRAGMA journal_mode = WAL; PRAGMA foreign_keys = ON; PRAGMA busy_timeout = 5000;
CREATE TABLE IF NOT EXISTS contas (
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  nick TEXT NOT NULL,
  nick_chave TEXT NOT NULL UNIQUE,
  senha_hash BLOB NOT NULL,
  senha_sal BLOB NOT NULL,
  criada INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS sessoes (
  token_hash TEXT PRIMARY KEY,
  conta_id INTEGER NOT NULL REFERENCES contas(id) ON DELETE CASCADE,
  criada INTEGER NOT NULL,
  expira INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS sessoes_conta ON sessoes(conta_id);
CREATE TABLE IF NOT EXISTS progresso (
  conta_id INTEGER PRIMARY KEY REFERENCES contas(id) ON DELETE CASCADE,
  dados TEXT NOT NULL,
  rev INTEGER NOT NULL,
  atualizado INTEGER NOT NULL
);`);
const q = {
  contaPorChave: db.prepare('SELECT * FROM contas WHERE nick_chave = ?'),
  novaConta: db.prepare('INSERT INTO contas (nick, nick_chave, senha_hash, senha_sal, criada) VALUES (?,?,?,?,?)'),
  novoProgresso: db.prepare('INSERT INTO progresso (conta_id, dados, rev, atualizado) VALUES (?,?,?,?)'),
  progresso: db.prepare('SELECT dados, rev, atualizado FROM progresso WHERE conta_id = ?'),
  gravar: db.prepare('UPDATE progresso SET dados = ?, rev = rev + 1, atualizado = ? WHERE conta_id = ? AND rev = ?'),
  novaSessao: db.prepare('INSERT INTO sessoes (token_hash, conta_id, criada, expira) VALUES (?,?,?,?)'),
  sessao: db.prepare('SELECT s.conta_id, s.expira, c.nick FROM sessoes s JOIN contas c ON c.id = s.conta_id WHERE s.token_hash = ?'),
  renovar: db.prepare('UPDATE sessoes SET expira = ? WHERE token_hash = ?'),
  apagarSessao: db.prepare('DELETE FROM sessoes WHERE token_hash = ?'),
  limparExpiradas: db.prepare('DELETE FROM sessoes WHERE expira < ?'),
  sessoesDaConta: db.prepare('SELECT token_hash FROM sessoes WHERE conta_id = ? ORDER BY criada ASC')
};
setInterval(() => { try { q.limparExpiradas.run(Date.now()); } catch {} }, 3600e3).unref();

// ---------- senha: scrypt (memória-dura, nativo do Node) + sal único por conta; comparação em tempo constante ----------
const SCRYPT = { N: 1 << 16, r: 8, p: 1, maxmem: 160 * 1024 * 1024 };
const hashSenha = (senha, sal) => new Promise((ok, erro) => crypto.scrypt(senha.normalize('NFKC'), sal, 64, SCRYPT, (e, k) => e ? erro(e) : ok(k)));
const SAL_FALSO = crypto.randomBytes(16);                                  // usado p/ gastar o mesmo tempo quando o nick não existe
const sha = t => crypto.createHash('sha256').update(t).digest('hex');
const agora = () => Date.now();

// ---------- limitador de tentativas ----------
const tentativas = new Map();
function bloqueado(chave){ const t = tentativas.get(chave); if (!t) return 0; if (agora() - t.inicio > JANELA_MS) { tentativas.delete(chave); return 0; } return t.n >= TENTATIVAS_MAX ? Math.ceil((JANELA_MS - (agora() - t.inicio)) / 1000) : 0; }
function falhou(chave){ const t = tentativas.get(chave); if (!t || agora() - t.inicio > JANELA_MS) tentativas.set(chave, { n: 1, inicio: agora() }); else t.n++; }
setInterval(() => { for (const [k, t] of tentativas) if (agora() - t.inicio > JANELA_MS) tentativas.delete(k); }, 60e3).unref();
const criacoes = new Map();                                                // no máx. 10 contas novas por hora por IP
function podeCriar(ip){ const t = criacoes.get(ip); if (!t || agora() - t.inicio > 3600e3) { criacoes.set(ip, { n: 1, inicio: agora() }); return true; } return ++t.n <= 10; }

// ---------- validação do progresso ----------
class Invalido extends Error {}
const falha = m => { throw new Invalido(m); };
const inteiro = (v, max = LIMITES.teto) => Number.isInteger(v) && v >= 0 && v <= max;
const objeto = v => v && typeof v === 'object' && !Array.isArray(v);
const json = (txt, chave) => { if (typeof txt !== 'string' || txt.length > 64 * 1024) falha(chave + ': tamanho'); try { return JSON.parse(txt); } catch { falha(chave + ': json'); } };
function validarDados(dados){
  if (!objeto(dados)) falha('dados');
  const saida = {};
  for (const [chave, txt] of Object.entries(dados)) {
    if (!CHAVES.includes(chave)) continue;                                  // ignora o que não é progresso (nunca guarda chaves arbitrárias)
    if (chave === 'lannyland.personagem') { if (typeof txt !== 'string' || !/^[\p{L}\p{N}_ -]{1,24}$/u.test(txt)) falha(chave); saida[chave] = txt; continue; }
    const v = json(txt, chave);
    switch (chave) {
      case 'lannyland.moedas.v1': case 'lannyland.cupcakes.v1': if (!objeto(v) || !inteiro(v.saldo)) falha(chave); break;
      case 'lannyland.compras.v1': if (!objeto(v) || !Array.isArray(v.comprados) || v.comprados.length > 50 || !v.comprados.every(n => typeof n === 'string' && /^[\p{L}\p{N}_ -]{1,24}$/u.test(n))) falha(chave); break;
      case 'lannyland.skins.v1':
        if (!objeto(v) || ![v.equipada, v.liberadas, v.progresso].every(objeto)) falha(chave);
        for (const [n, l] of Object.entries(v.liberadas)) if (!Array.isArray(l) || l.length > 100 || !l.every(s => typeof s === 'string' && s.length <= 40)) falha(chave + ': liberadas');
        for (const [n, s] of Object.entries(v.equipada)) if (s !== null && typeof s !== 'string' && typeof s !== 'number') falha(chave + ': equipada');
        break;
      case 'lannyland.codigos.v1': if (!objeto(v) || !objeto(v.usados) || Object.keys(v.usados).length > 500) falha(chave); break;
      case 'lannyland.progresso.v1': if (!objeto(v) || !inteiro(v.recorde, LIMITES.andarMax) || !inteiro(v.ultimo ?? 0, LIMITES.andarMax)) falha(chave); break;
      default: if (txt.length > 2000) falha(chave);                         // musica, qualidade: pequenos
    }
    saida[chave] = txt;
  }
  return saida;
}
// Regras entre o salvamento anterior e o novo: nada que o jogo só faz crescer pode diminuir; moedas sobem só de forma plausível.
function validarTransicao(antigo, novo, minutos){
  const lido = (d, c) => d && d[c] ? JSON.parse(d[c]) : null;
  for (const [c, lim] of [['lannyland.moedas.v1', LIMITES.moedas], ['lannyland.cupcakes.v1', LIMITES.cupcakes]]) {
    const a = lido(antigo, c)?.saldo ?? 0, n = lido(novo, c)?.saldo;
    if (n === undefined) continue;
    const permitido = lim.base + lim.porMinuto * Math.min(minutos, 60 * 24 * 30);
    if (n - a > permitido) falha(c + ': aumento acima do permitido');
  }
  const ca = lido(antigo, 'lannyland.compras.v1')?.comprados || [], cn = lido(novo, 'lannyland.compras.v1')?.comprados;
  if (cn && !ca.every(x => cn.includes(x))) falha('compras: não podem ser removidas');
  const ua = Object.keys(lido(antigo, 'lannyland.codigos.v1')?.usados || {}), un = lido(novo, 'lannyland.codigos.v1')?.usados;
  if (un && !ua.every(x => x in un)) falha('códigos usados não podem ser removidos');
  const sa = lido(antigo, 'lannyland.skins.v1')?.liberadas || {}, sn = lido(novo, 'lannyland.skins.v1')?.liberadas;
  if (sn) for (const [p, l] of Object.entries(sa)) if (!l.every(x => (sn[p] || []).includes(x))) falha('skins liberadas não podem ser removidas');
  const ra = lido(antigo, 'lannyland.progresso.v1')?.recorde ?? 0, rn = lido(novo, 'lannyland.progresso.v1')?.recorde;
  if (rn !== undefined) { if (rn < ra) falha('recorde não pode diminuir'); if (rn - ra > LIMITES.andarBase + LIMITES.andarPorMinuto * Math.min(minutos, 60 * 24 * 30)) falha('recorde: aumento acima do permitido'); }
}

// ---------- HTTP ----------
const CABECALHOS = {
  'X-Content-Type-Options': 'nosniff', 'Referrer-Policy': 'no-referrer', 'X-Frame-Options': 'SAMEORIGIN', 'Cache-Control': 'no-store'
};
function cors(req, res){
  const o = req.headers.origin;
  if (ORIGENS.includes('*')) res.setHeader('Access-Control-Allow-Origin', '*');
  else if (o && ORIGENS.includes(o)) { res.setHeader('Access-Control-Allow-Origin', o); res.setHeader('Vary', 'Origin'); }
  res.setHeader('Access-Control-Allow-Headers', 'Authorization, Content-Type'); res.setHeader('Access-Control-Allow-Methods', 'GET, POST, PUT, OPTIONS'); res.setHeader('Access-Control-Max-Age', '600');
}
const enviar = (res, status, corpo, extra = {}) => { const t = JSON.stringify(corpo); res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8', 'Content-Length': Buffer.byteLength(t), ...CABECALHOS, ...extra }); res.end(t); };
function lerCorpo(req){
  return new Promise((ok, erro) => {
    let n = 0; const partes = [];
    req.on('data', c => { n += c.length; if (n > CORPO_MAX) { erro(Object.assign(new Error('grande'), { status: 413 })); req.destroy(); } else partes.push(c); });
    req.on('end', () => { try { const t = Buffer.concat(partes).toString('utf8'); ok(t ? JSON.parse(t) : {}); } catch { erro(Object.assign(new Error('json'), { status: 400 })); } });
    req.on('error', erro);
  });
}
const ipDe = req => CONFIAR_PROXY ? String(req.headers['x-forwarded-for'] || '').split(',')[0].trim() || req.socket.remoteAddress : req.socket.remoteAddress;
function autenticar(req){
  const m = /^Bearer ([A-Za-z0-9_-]{20,100})$/.exec(req.headers.authorization || ''); if (!m) return null;
  const h = sha(m[1]), s = q.sessao.get(h); if (!s || s.expira < agora()) { if (s) q.apagarSessao.run(h); return null; }
  q.renovar.run(agora() + SESSAO_DIAS * 864e5, h);
  return { contaId: s.conta_id, nick: s.nick, hash: h };
}
function novaSessao(contaId){
  const token = crypto.randomBytes(32).toString('base64url'), h = sha(token);
  q.novaSessao.run(h, contaId, agora(), agora() + SESSAO_DIAS * 864e5);
  const todas = q.sessoesDaConta.all(contaId); for (const s of todas.slice(0, Math.max(0, todas.length - SESSOES_MAX))) q.apagarSessao.run(s.token_hash);
  return token;
}
const chaveNick = nick => nick.normalize('NFKC').toLocaleLowerCase('pt-BR');
const lerProgresso = id => { const p = q.progresso.get(id); return p ? { rev: p.rev, dados: JSON.parse(p.dados), atualizado: p.atualizado } : { rev: 0, dados: {}, atualizado: 0 }; };

async function rota(req, res, url){
  const { pathname } = url, m = req.method;
  if (pathname === '/api/saude') return enviar(res, 200, { ok: true });
  if (pathname === '/api/registrar' && m === 'POST') {
    const c = await lerCorpo(req), ip = ipDe(req);
    const nick = typeof c.nick === 'string' ? c.nick.trim() : '', senha = typeof c.senha === 'string' ? c.senha : '';
    if (!nick || !senha) return enviar(res, 400, { erro: 'campos', mensagem: 'Preencha o Nick e a Senha.' });
    if (!NICK_RE.test(nick)) return enviar(res, 400, { erro: 'nick', mensagem: 'O Nick deve ter de 3 a 16 caracteres (letras, números, _ . -).' });
    if (senha.length < SENHA_MIN || senha.length > SENHA_MAX) return enviar(res, 400, { erro: 'senha', mensagem: `A senha deve ter de ${SENHA_MIN} a ${SENHA_MAX} caracteres.` });
    if (!podeCriar(ip)) return enviar(res, 429, { erro: 'limite', mensagem: 'Muitas contas criadas deste local. Tente mais tarde.' });
    let inicial = {}; if (c.dados !== undefined) { try { inicial = validarDados(c.dados); } catch { inicial = {}; } }   // adota o progresso que já existia neste aparelho
    if (inicial['lannyland.moedas.v1'] || inicial['lannyland.cupcakes.v1']) {                                           // conta nova: sem saldo "inventado"
      const lim = (k, max) => { if (inicial[k]) { const v = JSON.parse(inicial[k]); if (v.saldo > max) inicial[k] = JSON.stringify({ ...v, saldo: max }); } };
      lim('lannyland.moedas.v1', 200000); lim('lannyland.cupcakes.v1', 20000);
    }
    const chave = chaveNick(nick);
    if (q.contaPorChave.get(chave)) return enviar(res, 409, { erro: 'nick_em_uso', mensagem: 'Este Nick já está em uso!' });
    const sal = crypto.randomBytes(16), hash = await hashSenha(senha, sal);
    let id;
    try {
      db.exec('BEGIN IMMEDIATE');
      const r = q.novaConta.run(nick, chave, hash, sal, agora()); id = Number(r.lastInsertRowid);
      q.novoProgresso.run(id, JSON.stringify(inicial), Object.keys(inicial).length ? 1 : 0, agora());
      db.exec('COMMIT');
    } catch (e) { try { db.exec('ROLLBACK'); } catch {} if (/UNIQUE/i.test(String(e.message))) return enviar(res, 409, { erro: 'nick_em_uso', mensagem: 'Este Nick já está em uso!' }); throw e; }
    const token = novaSessao(id), p = lerProgresso(id);
    return enviar(res, 201, { token, nick, rev: p.rev, dados: p.dados });
  }
  if (pathname === '/api/entrar' && m === 'POST') {
    const c = await lerCorpo(req), ip = ipDe(req);
    const nick = typeof c.nick === 'string' ? c.nick.trim() : '', senha = typeof c.senha === 'string' ? c.senha : '';
    if (!nick || !senha) return enviar(res, 400, { erro: 'campos', mensagem: 'Preencha o Nick e a Senha.' });
    const chave = chaveNick(nick), k1 = 'ip:' + ip, k2 = 'nick:' + chave;
    const espera = Math.max(bloqueado(k1), bloqueado(k2));
    if (espera) return enviar(res, 429, { erro: 'limite', mensagem: `Muitas tentativas. Tente de novo em ${Math.ceil(espera / 60)} min.` }, { 'Retry-After': String(espera) });
    const conta = q.contaPorChave.get(chave);
    const hash = await hashSenha(senha.slice(0, 200), conta ? conta.senha_sal : SAL_FALSO);
    const certo = conta && hash.length === conta.senha_hash.length && crypto.timingSafeEqual(hash, Buffer.from(conta.senha_hash));
    if (!certo) { falhou(k1); falhou(k2); return enviar(res, 401, { erro: 'credenciais', mensagem: 'Nick ou senha incorretos!' }); }
    tentativas.delete(k2);
    const token = novaSessao(conta.id), p = lerProgresso(conta.id);
    return enviar(res, 200, { token, nick: conta.nick, rev: p.rev, dados: p.dados });
  }
  // ---- daqui em diante: só com sessão válida; cada rota enxerga apenas a conta da sessão ----
  const sessao = pathname.startsWith('/api/') ? autenticar(req) : null;
  if (pathname.startsWith('/api/')) {
    if (!sessao) return enviar(res, 401, { erro: 'sessao', mensagem: 'Sessão expirada. Entre novamente.' });
    if (pathname === '/api/sair' && m === 'POST') { q.apagarSessao.run(sessao.hash); return enviar(res, 200, { ok: true }); }
    if (pathname === '/api/progresso' && m === 'GET') { const p = lerProgresso(sessao.contaId); return enviar(res, 200, { nick: sessao.nick, rev: p.rev, dados: p.dados }); }
    if (pathname === '/api/progresso' && m === 'PUT') {
      const c = await lerCorpo(req);
      if (!Number.isInteger(c.rev) || c.rev < 0) return enviar(res, 400, { erro: 'rev', mensagem: 'Requisição inválida.' });
      let novo; try { novo = validarDados(c.dados); } catch (e) { if (e instanceof Invalido) return enviar(res, 422, { erro: 'invalido', mensagem: 'Dados de progresso inválidos.' }); throw e; }
      let resposta;
      db.exec('BEGIN IMMEDIATE');
      try {
        const atual = q.progresso.get(sessao.contaId);
        if (atual.rev !== c.rev) { db.exec('ROLLBACK'); const p = lerProgresso(sessao.contaId); return enviar(res, 409, { erro: 'conflito', mensagem: 'O progresso foi alterado em outro aparelho.', rev: p.rev, dados: p.dados }); }
        const antigo = JSON.parse(atual.dados);
        const mesclado = { ...antigo, ...novo };                          // chaves ausentes no envio permanecem como estavam
        try { validarTransicao(antigo, mesclado, Math.max(0, (agora() - atual.atualizado) / 60000)); }
        catch (e) { db.exec('ROLLBACK'); if (e instanceof Invalido) return enviar(res, 422, { erro: 'rejeitado', mensagem: 'Alteração de progresso rejeitada pelo servidor.' }); throw e; }
        q.gravar.run(JSON.stringify(mesclado), agora(), sessao.contaId, c.rev);
        db.exec('COMMIT'); resposta = { ok: true, rev: c.rev + 1 };
      } catch (e) { try { db.exec('ROLLBACK'); } catch {} throw e; }
      return enviar(res, 200, resposta);
    }
    return enviar(res, 404, { erro: 'rota' });
  }
  if ((pathname === '/' || pathname === '/index.html') && m === 'GET') {
    try { const t = fs.readFileSync(HTML); res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Content-Length': t.length, ...CABECALHOS, 'Cache-Control': 'no-cache' }); return res.end(t); }
    catch { return enviar(res, 404, { erro: 'html', mensagem: 'Coloque o jogo em ' + HTML }); }
  }
  return enviar(res, 404, { erro: 'rota' });
}

const servidor = http.createServer(async (req, res) => {
  cors(req, res);
  if (req.method === 'OPTIONS') { res.writeHead(204); return res.end(); }
  try { await rota(req, res, new URL(req.url, 'http://x')); }
  catch (e) {
    if (e.status) return enviar(res, e.status, { erro: 'requisicao', mensagem: 'Requisição inválida.' });
    console.error(new Date().toISOString(), e); if (!res.headersSent) enviar(res, 500, { erro: 'interno', mensagem: 'Erro no servidor.' });
  }
});
servidor.requestTimeout = 15000;
servidor.listen(PORTA, () => console.log(`Lanny Land: servidor de contas em http://localhost:${PORTA}  (banco: ${BANCO})`));
for (const s of ['SIGINT', 'SIGTERM']) process.on(s, () => { servidor.close(); try { db.close(); } catch {} process.exit(0); });
