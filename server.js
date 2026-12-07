// Servidor ONLINE do Lanny Land — Node.js puro (sem dependências): HTTP + WebSocket (RFC 6455) escritos à mão.
// Uso:  node server.js            (porta 8080, ou PORT=3000 node server.js)
//       GAME_HTML=caminho/do/jogo.html  → também serve o jogo em "/" (assim o cliente já conecta sozinho no mesmo endereço)
'use strict';
const http = require('http'), crypto = require('crypto'), fs = require('fs'), path = require('path');
const PORTA = +process.env.PORT || 8080;
const JOGO = process.env.GAME_HTML || path.join(__dirname, '..', 'Lanny_Land_HUD.html');
const LIM = {nome:16, sala:24, chat:120, maxJog:8, minJog:1, graca:{aguardando:12e3, partida:90e3}, estadoMs:30, danoMs:350};
const ALFA = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';

// ---------- WebSocket mínimo ----------
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
function quadro(op, dados){
  const buf = Buffer.isBuffer(dados) ? dados : Buffer.from(dados), n = buf.length;
  const cab = n < 126 ? Buffer.from([0x80 | op, n]) : n < 65536 ? Buffer.from([0x80 | op, 126, n >> 8, n & 255]) : (() => { const b = Buffer.alloc(10); b[0] = 0x80 | op; b[1] = 127; b.writeBigUInt64BE(BigInt(n), 2); return b; })();
  return Buffer.concat([cab, buf]);
}
class Conexao {
  constructor(socket, aoMensagem, aoFechar){
    this.socket = socket; this.buf = Buffer.alloc(0); this.vivo = true; this.pong = Date.now(); this.aoMensagem = aoMensagem; this.aoFechar = aoFechar; this.frag = [];
    socket.on('data', d => { this.buf = Buffer.concat([this.buf, d]); try { this.ler(); } catch { this.fechar(); } });
    socket.on('close', () => this.fechar()); socket.on('error', () => this.fechar());
  }
  ler(){
    for (;;) {
      const b = this.buf; if (b.length < 2) return;
      const fin = !!(b[0] & 128), op = b[0] & 15, mascara = !!(b[1] & 128); let n = b[1] & 127, i = 2;
      if (n === 126) { if (b.length < 4) return; n = b.readUInt16BE(2); i = 4; } else if (n === 127) { if (b.length < 10) return; n = Number(b.readBigUInt64BE(2)); i = 10; }
      if (n > 1 << 20) return this.fechar();
      if (b.length < i + (mascara ? 4 : 0) + n) return;
      let dados = b.subarray(i + (mascara ? 4 : 0), i + (mascara ? 4 : 0) + n);
      if (mascara) { const m = b.subarray(i, i + 4), o = Buffer.alloc(n); for (let k = 0; k < n; k++) o[k] = dados[k] ^ m[k & 3]; dados = o; }
      this.buf = b.subarray(i + (mascara ? 4 : 0) + n);
      if (op === 8) return this.fechar();
      if (op === 9) { this.socket.write(quadro(10, dados)); continue; }
      if (op === 10) { this.pong = Date.now(); continue; }
      this.frag.push(dados);
      if (fin) { const t = Buffer.concat(this.frag).toString('utf8'); this.frag = []; this.aoMensagem(t); }
    }
  }
  enviar(obj){ if (this.vivo) try { this.socket.write(quadro(1, JSON.stringify(obj))); } catch { this.fechar(); } }
  fechar(){ if (!this.vivo) return; this.vivo = false; try { this.socket.destroy(); } catch {} this.aoFechar(); }
}

// ---------- Estado do servidor ----------
const salas = new Map();          // código → sala
const porToken = new Map();       // token → jogador
const agora = () => Date.now();
const limpa = (s, n) => String(s ?? '').replace(/[\u0000-\u001f<>]/g, '').trim().slice(0, n);
const codigoNovo = () => { for (;;) { let c = ''; for (let i = 0; i < 5; i++) c += ALFA[crypto.randomInt(ALFA.length)]; if (!salas.has(c)) return c; } };
const num = (v, m = 1e5) => Number.isFinite(+v) ? Math.max(-m, Math.min(m, +v)) : 0;

function visao(s){
  return {codigo:s.codigo, nome:s.nome, max:s.max, publica:s.publica, host:s.host, estado:s.estado, andar:s.andar, seed:s.seed,
    jogadores:[...s.jogadores.values()].map(p => ({id:p.id, nome:p.nome, personagem:p.personagem, skin:p.skin, pronto:p.pronto, conectado:p.conectado, vivo:p.vivo}))};
}
const resumo = s => ({codigo:s.codigo, nome:s.nome, host:s.jogadores.get(s.host)?.nome || '?', jogadores:[...s.jogadores.values()].filter(p => p.conectado).length, max:s.max, estado:s.estado});
const listaPublica = () => [...salas.values()].filter(s => s.publica).map(resumo);
function paraSala(s, msg, exceto){ s.jogadores.forEach(p => { if (p.id !== exceto && p.conectado) p.ws?.enviar(msg); }); }
function difundirSala(s){ paraSala(s, {t:'sala', sala:visao(s)}); }
function aviso(s, txt){ paraSala(s, {t:'chat', sis:true, txt, ts:agora()}); }
const ativos = s => [...s.jogadores.values()].filter(p => p.conectado && p.vivo);

function escolherHost(s){                               // Host caiu → o primeiro jogador conectado assume
  const atual = s.jogadores.get(s.host);
  if (atual?.conectado) return;
  const novo = [...s.jogadores.values()].find(p => p.conectado);
  if (novo) { s.host = novo.id; aviso(s, novo.nome + ' agora é o Host.'); }
}
function verificarAvanco(s){
  if (s.estado !== 'partida') return;
  const a = ativos(s);
  if (!a.length) {                                       // ninguém vivo: a partida acaba e todos voltam ao lobby
    s.estado = 'aguardando'; s.jogadores.forEach(p => { p.pronto = false; p.vivo = true; p.prox = 0; }); s.maquinas.clear();
    paraSala(s, {t:'fim-partida'}); difundirSala(s); return;
  }
  if (a.every(p => p.prox === s.andar)) {                // todos os vivos chegaram ao elevador / saíram da Boss Zone
    s.andar++; s.maquinas.clear(); s.jogadores.forEach(p => { p.prox = 0; });
    paraSala(s, {t:'avancar', andar:s.andar, seed:s.seed}); difundirSala(s);
  }
}
function remover(s, p, motivo){
  s.jogadores.delete(p.id); porToken.delete(p.token);
  if (motivo) aviso(s, p.nome + ' ' + motivo);
  if (!s.jogadores.size) { salas.delete(s.codigo); return; }
  escolherHost(s); verificarAvanco(s); difundirSala(s);
}
function desconectou(p){
  const s = p.sala && salas.get(p.sala); if (!s) return;
  p.conectado = false; p.ws = null;
  aviso(s, p.nome + ' desconectou.');
  escolherHost(s); verificarAvanco(s); difundirSala(s);
  const graca = LIM.graca[s.estado];
  clearTimeout(p.timer); p.timer = setTimeout(() => { if (!p.conectado && salas.get(p.sala) === s && s.jogadores.get(p.id) === p) remover(s, p, 'saiu da sala.'); }, graca);
}

function tratar(c, txt){
  let m; try { m = JSON.parse(txt); } catch { return; }
  if (!m || typeof m.t !== 'string') return;
  const erro = msg => c.enviar({t:'erro', msg});
  if (m.t === 'hello') {
    const token = limpa(m.token, 48) || crypto.randomBytes(12).toString('hex');
    let p = porToken.get(token);
    if (!p) { p = {id:crypto.randomBytes(4).toString('hex'), token, nome:'', conectado:false, sala:null, personagem:'Lanny', skin:'classico', pronto:false, vivo:true, prox:0, ultEstado:0, ultDano:0, chatT:[]}; porToken.set(token, p); }
    clearTimeout(p.timer);
    if (p.ws && p.ws !== c) { const velho = p.ws; p.ws = null; velho.fechar(); }
    p.ws = c; c.jogador = p; p.conectado = true; p.nome = limpa(m.nome, LIM.nome) || p.nome || 'Jogador';
    c.enviar({t:'bemvindo', id:p.id, token});
    const s = p.sala && salas.get(p.sala);
    if (s && s.jogadores.get(p.id) === p) {              // reconexão: mesma vaga, mesmo personagem (nada de duplicar)
      aviso(s, p.nome + ' reconectou.'); escolherHost(s);
      c.enviar({t:'sala', sala:visao(s)}); difundirSala(s);
      if (s.estado === 'partida') c.enviar({t:'retomar', andar:s.andar, seed:s.seed, maquinas:[...s.maquinas]});
    } else { p.sala = null; }
    return;
  }
  const p = c.jogador; if (!p) return erro('Envie hello primeiro.');
  const s = p.sala && salas.get(p.sala);
  switch (m.t) {
    case 'listar': return c.enviar({t:'salas', salas:listaPublica()});
    case 'criar': {
      if (s) return erro('Você já está em uma sala.');
      const sala = {codigo:codigoNovo(), nome:limpa(m.nome, LIM.sala) || (p.nome + ' - sala'), max:Math.max(2, Math.min(LIM.maxJog, +m.max || 4)), publica:m.publica !== false,
        host:p.id, estado:'aguardando', andar:1, seed:0, jogadores:new Map(), maquinas:new Set()};
      salas.set(sala.codigo, sala); Object.assign(p, {sala:sala.codigo, personagem:limpa(m.personagem, 20) || 'Lanny', skin:limpa(m.skin, 24) || 'classico', pronto:false, vivo:true, prox:0});
      sala.jogadores.set(p.id, p); return c.enviar({t:'sala', sala:visao(sala)});
    }
    case 'entrar': {
      if (s) return erro('Você já está em uma sala.');
      const sala = salas.get(limpa(m.codigo, 8).toUpperCase());
      if (!sala) return erro('Código inválido: essa sala não existe.');
      if (sala.estado === 'partida') return erro('Essa partida já começou.');
      if ([...sala.jogadores.values()].length >= sala.max) return erro('A sala está cheia.');
      Object.assign(p, {sala:sala.codigo, personagem:limpa(m.personagem, 20) || 'Lanny', skin:limpa(m.skin, 24) || 'classico', pronto:false, vivo:true, prox:0});
      sala.jogadores.set(p.id, p); aviso(sala, p.nome + ' entrou na sala.'); difundirSala(sala); return;
    }
    case 'sair': if (s) { p.sala = null; remover(s, p, 'saiu da sala.'); } return c.enviar({t:'saiu'});
  }
  if (!s) return;
  switch (m.t) {
    case 'personagem': if (s.estado === 'aguardando') { p.personagem = limpa(m.personagem, 20) || p.personagem; p.skin = limpa(m.skin, 24) || p.skin; p.pronto = false; difundirSala(s); } return;
    case 'pronto': if (s.estado === 'aguardando') { p.pronto = !!m.v; difundirSala(s); } return;
    case 'iniciar': {
      if (s.host !== p.id) return erro('Só o Host pode iniciar.');
      if (s.estado !== 'aguardando') return;
      const outros = [...s.jogadores.values()].filter(q => q.id !== p.id && q.conectado);
      if (outros.some(q => !q.pronto)) return erro('Nem todos estão prontos.');
      s.estado = 'partida'; s.andar = 1; s.seed = crypto.randomInt(1, 2 ** 31 - 1); s.maquinas.clear();
      s.jogadores.forEach(q => { q.vivo = true; q.prox = 0; });
      paraSala(s, {t:'partida', andar:1, seed:s.seed}); difundirSala(s); return;
    }
    case 'chat': {
      const t = agora(); p.chatT = p.chatT.filter(x => t - x < 3000); if (p.chatT.length >= 5) return; p.chatT.push(t);
      const txt = limpa(m.txt, LIM.chat); if (txt) paraSala(s, {t:'chat', de:p.nome, id:p.id, txt, ts:t}); return;
    }
    case 'estado': {                                      // posição/animação/vida: só retransmite (limitado a ~30/s) para quem está na sala
      const t = agora(); if (t - p.ultEstado < LIM.estadoMs || s.estado !== 'partida') return; p.ultEstado = t;
      const e = {id:p.id}; for (const k of ['x','z','y','g','mv','co','hp','hpm','st','stm','an','mq','n','vo','vot','mqa','mqn']) e[k] = num(m[k]);
      for (const k of ['oc','da','bz','fa']) e[k] = m[k] ? 1 : 0; e.pj = p.personagem; e.sk = p.skin; e.t = 'estado';
      return paraSala(s, e, p.id);
    }
    case 'inimigos': if (s.host === p.id && s.estado === 'partida' && Array.isArray(m.l) && m.l.length < 200) return paraSala(s, {t:'inimigos', an:num(m.an), l:m.l}, p.id); return;
    case 'ato': {                                          // jogador (não Host) atordoou um Açucarado: o Host é quem simula os inimigos
      if (s.estado !== 'partida' || s.host === p.id) return;
      const h = s.jogadores.get(s.host); return h?.ws?.enviar({t:'ato', i:Math.floor(num(m.i, 500)), s:Math.max(0, Math.min(6, num(m.s)))});
    }
    case 'maquina': {
      if (s.estado !== 'partida' || +m.andar !== s.andar) return;
      const i = Math.floor(num(m.i, 1000)), k = String(i);
      if (s.maquinas.has(k)) return c.enviar({t:'maquina-ack', i, primeiro:false});
      s.maquinas.add(k); c.enviar({t:'maquina-ack', i, primeiro:true}); return paraSala(s, {t:'maquina', i, por:p.id}, p.id);
    }
    case 'dano': {                                        // só o Host aplica dano de Açucarados a outros jogadores; o servidor limita o valor e a frequência
      if (s.host !== p.id || s.estado !== 'partida') return;
      const alvo = s.jogadores.get(String(m.alvo)); if (!alvo || !alvo.conectado || !alvo.vivo || alvo.id === p.id) return;
      const t = agora(); if (t - alvo.ultDano < LIM.danoMs) return; alvo.ultDano = t;
      return alvo.ws.enviar({t:'dano', q:Math.max(0, Math.min(40, num(m.q))), de:p.id});
    }
    case 'pronto-andar': if (s.estado === 'partida' && +m.andar === s.andar) { p.prox = s.andar; verificarAvanco(s); } return;
    case 'eliminado': if (s.estado === 'partida') { p.vivo = false; aviso(s, p.nome + ' foi eliminado.'); difundirSala(s); verificarAvanco(s); } return;
  }
}

// ---------- HTTP ----------
const servidor = http.createServer((req, res) => {
  const cab = {'Access-Control-Allow-Origin':'*', 'Cache-Control':'no-store'};
  if (req.url === '/salas') { res.writeHead(200, {...cab, 'Content-Type':'application/json'}); return res.end(JSON.stringify(listaPublica())); }
  if (req.url === '/saude') { res.writeHead(200, cab); return res.end('ok'); }
  if (req.url === '/' || req.url.startsWith('/?')) {
    fs.readFile(JOGO, (e, d) => { if (e) { res.writeHead(404, cab); return res.end('Servidor do Lanny Land no ar. Defina GAME_HTML para servir o jogo aqui.'); } res.writeHead(200, {...cab, 'Content-Type':'text/html; charset=utf-8'}); res.end(d); });
    return;
  }
  res.writeHead(404, cab); res.end();
});
servidor.on('upgrade', (req, socket) => {
  const chave = req.headers['sec-websocket-key'];
  if (!chave || req.url.split('?')[0] !== '/ws') return socket.destroy();
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + crypto.createHash('sha1').update(chave + GUID).digest('base64') + '\r\n\r\n');
  socket.setNoDelay(true);
  const c = new Conexao(socket, txt => tratar(c, txt), () => { const p = c.jogador; if (p && p.ws === c) desconectou(p); });
  conexoes.add(c); socket.on('close', () => conexoes.delete(c));
});
const conexoes = new Set();
setInterval(() => conexoes.forEach(c => { if (agora() - c.pong > 40e3) return c.fechar(); try { c.socket.write(quadro(9, 'p')); } catch {} }), 15e3).unref();
if (require.main === module) servidor.listen(PORTA, () => console.log('Lanny Land ONLINE na porta ' + PORTA + '  (WebSocket em /ws)'));
module.exports = {servidor, salas};
