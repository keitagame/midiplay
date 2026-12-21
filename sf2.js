// SoundFont2 パーサー + Web Audio シンセサイザー

const SF_ADD = [0, 1, 2, 3, 4, 12, 45, 50, 8, 9, 17, 33, 34, 35, 36, 37, 38, 39, 40, 48, 51, 52, 56, 11, 25, 26, 27, 28, 29];
const SF_DEF = { 8: 13500, 33: -12000, 34: -12000, 35: -12000, 36: -12000, 38: -12000, 56: 100, 25: -12000, 26: -12000, 27: -12000, 28: -12000 };
const SF_ATTEN_SCALE = 0.4;
const tc = x => Math.pow(2, x / 1200);
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));

// ベロシティ→減衰量のモジュレータ(SF2.04 8.4.1の既定値: 960cB、凹カーブ、反転)
const SF_VEL_DEF = { '1282,0': { src: 0x0502, amt: 960, asrc: 0 } };
const concave = x => x >= 1 ? 1 : Math.min(1, -40 / 96 * Math.log10(1 - x));
function modCB(m, vel) {
  if (m.asrc) return 0; // 第2ソース付きは未対応
  let x = vel / 127;
  if (m.src & 0x100) x = 1 - x;
  const type = m.src >> 10;
  const y = type === 1 ? concave(x) : type === 2 ? 1 - concave(1 - x) : type === 3 ? +(x >= 0.5) : x;
  return m.amt * (m.src & 0x200 ? 2 * y - 1 : y);
}

class SF2 {
  constructor(buf) {
    const v = new DataView(buf), u8 = new Uint8Array(buf);
    const str = (o, n) => {
      let s = '';
      for (let i = 0; i < n && u8[o + i]; i++) s += String.fromCharCode(u8[o + i]);
      return s;
    };
    if (buf.byteLength < 12 || str(0, 4) !== 'RIFF' || str(8, 4) !== 'sfbk') {
      throw new Error('SF2ファイルではありません');
    }
    const ch = {};
    let o = 12;
    const fileEnd = Math.min(buf.byteLength, 8 + v.getUint32(4, true));
    while (o + 8 <= fileEnd) {
      const id = str(o, 4), size = v.getUint32(o + 4, true);
      if (id === 'LIST') {
        let p = o + 12;
        const e = Math.min(o + 8 + size, fileEnd);
        while (p + 8 <= e) {
          const cs = v.getUint32(p + 4, true);
          ch[str(p, 4)] = { off: p + 8, size: cs };
          p += 8 + cs + (cs & 1);
        }
      }
      o += 8 + size + (size & 1);
    }
    if (!ch.smpl || !ch.phdr || !ch.shdr) throw new Error('SF2の必須データが見つかりません');

    const sm = ch.smpl;
    this.pcm = sm.off % 2 === 0
      ? new Int16Array(buf, sm.off, sm.size >> 1)
      : new Int16Array(buf.slice(sm.off, sm.off + (sm.size & ~1)));

    // sm24: 24bitサンプルの下位8bit(smplと同じ点数のときだけ有効)
    this.lsb = ch.sm24 && ch.sm24.size >= (sm.size >> 1) ? new Uint8Array(buf, ch.sm24.off, sm.size >> 1) : null;
    this.name = ch.INAM ? str(ch.INAM.off, Math.min(ch.INAM.size, 256)) : '';

    const recs = (c, sz, fn) => {
      const r = [];
      if (!ch[c]) return r;
      for (let p = ch[c].off; p + sz <= ch[c].off + ch[c].size; p += sz) r.push(fn(p));
      return r;
    };
    const mod = p => ({ src: v.getUint16(p, true), dest: v.getUint16(p + 2, true), amt: v.getInt16(p + 4, true), asrc: v.getUint16(p + 6, true) });
    const gens = c => recs(c, 4, p => ({ op: v.getUint16(p, true), lo: v.getUint8(p + 2), hi: v.getUint8(p + 3), s: v.getInt16(p + 2, true) }));
    const phdr = recs('phdr', 38, p => ({ name: str(p, 20), num: v.getUint16(p + 20, true), bank: v.getUint16(p + 22, true), bag: v.getUint16(p + 24, true) }));
    this.D = {
      pbag: recs('pbag', 4, p => ({ gen: v.getUint16(p, true), mod: v.getUint16(p + 2, true) })),
      pmod: recs('pmod', 10, mod),
      pgen: gens('pgen'),
      inst: recs('inst', 22, p => ({ bag: v.getUint16(p + 20, true) })),
      ibag: recs('ibag', 4, p => ({ gen: v.getUint16(p, true), mod: v.getUint16(p + 2, true) })),
      imod: recs('imod', 10, mod),
      igen: gens('igen'),
    };
    this.shdr = recs('shdr', 46, p => ({
      start: v.getUint32(p + 20, true), end: v.getUint32(p + 24, true),
      sLoop: v.getUint32(p + 28, true), eLoop: v.getUint32(p + 32, true),
      rate: v.getUint32(p + 36, true), pitch: v.getUint8(p + 40), corr: v.getInt8(p + 41),
    }));
    this.pre = {};
    this.list = phdr.slice(0, -1).map((h, i) => ({ name: h.name, bank: h.bank, num: h.num, z0: h.bag, z1: phdr[i + 1].bag, regions: null }));
    for (const p of this.list) { const k = p.bank * 128 + p.num; if (!this.pre[k]) this.pre[k] = p; }
    this.cache = {};
  }

  // バンク/プログラムからプリセットを探す(無ければGM的にフォールバック)
  find(bank, prog) {
    return this.pre[bank * 128 + prog]
      || (bank === 128 ? this.pre[128 * 128] : null)
      || this.pre[prog] || this.pre[0] || this.list[0] || null;
  }

  zones(bags, gens, mods, from, to, last) {
    const z = [];
    for (let b = from; b < to && bags[b + 1]; b++) {
      const m = {};
      for (let g = bags[b].gen; g < bags[b + 1].gen; g++) {
        m[gens[g].op] = gens[g];
        if (gens[g].op === last) break; // instrument / sampleID は最後のジェネレータ
      }
      m.vel = {};
      for (let k = bags[b].mod; k < bags[b + 1].mod && mods[k]; k++) {
        const d = mods[k];
        if (d.dest === 48 && (d.src & 0xFF) === 2) m.vel[d.src + ',' + d.asrc] = d;
      }
      z.push(m);
    }
    return z;
  }

  // プリセット → 演奏領域(region)の配列(初回使用時に構築)
  regions(p) {
    if (p.regions) return p.regions;
    const { pbag, pgen, pmod, inst, ibag, igen, imod } = this.D, out = [];
    const pz = this.zones(pbag, pgen, pmod, p.z0, p.z1, 41);
    const pg = pz.length && !pz[0][41] ? pz.shift() : {};
    for (const z of pz) {
      if (!z[41] || !inst[z[41].s + 1]) continue;
      const ii = z[41].s;
      const iz = this.zones(ibag, igen, imod, inst[ii].bag, inst[ii + 1].bag, 53);
      const ig = iz.length && !iz[0][53] ? iz.shift() : {};
      for (const y of iz) {
        if (!y[53]) continue;
        const I = Object.assign({}, ig, y), P = Object.assign({}, pg, z);
        const rng = op => {
          const a = I[op] || { lo: 0, hi: 127 }, b = P[op] || { lo: 0, hi: 127 };
          return [Math.max(a.lo, b.lo), Math.min(a.hi, b.hi)];
        };
        const [k0, k1] = rng(43), [v0, v1] = rng(44);
        if (k0 > k1 || v0 > v1) continue;
        const g = {};
        for (const op of SF_ADD) g[op] = (I[op] ? I[op].s : (SF_DEF[op] || 0)) + (P[op] ? P[op].s : 0);
        g.mode = I[54] ? I[54].s : 0;
        g.excl = I[57] ? I[57].s : 0;
        g.root = I[58] ? I[58].s : -1;
        const velMods = [
          ...Object.values({ ...SF_VEL_DEF, ...ig.vel, ...y.vel }),
          ...Object.values({ ...pg.vel, ...z.vel }),
        ];
        out.push({ k0, k1, v0, v1, g, velMods, si: I[53].s });
      }
    }
    return (p.regions = out);
  }

  sample(i) {
    if (this.cache[i]) return this.cache[i];
    const s = this.shdr[i], n = Math.max(1, s.end - s.start);
    const data = new Float32Array(n), pcm = this.pcm, lsb = this.lsb;
    for (let j = 0; j < n; j++) data[j] = ((pcm[s.start + j] || 0) + (lsb ? lsb[s.start + j] / 256 : 0)) / 32768;
    return (this.cache[i] = { data, rate: clamp(s.rate, 8000, 96000), s });
  }
}

// 音声スレッドで全ボイスを1サンプルずつ合成する
function sfWorklet() {
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  registerProcessor('sf2', class extends AudioWorkletProcessor {
    constructor() {
      super();
      this.smp = {}; this.q = []; this.v = [];
      this.ch = Array.from({ length: 16 }, () => this.chan());
      this.port.onmessage = ({ data: m }) => {
        if (m.type === 'sample') this.smp[m.id] = m.data;
        else if (m.type === 'clear') { this.smp = {}; this.v = []; this.q = []; }
        else if (m.type === 'reset') { this.q = []; this.v.forEach(v => this.release(v, 0.05)); this.ch = this.ch.map(() => this.chan()); }
        else if (m.type === 'stop') { this.q = []; this.v.forEach(v => this.release(v, 0.05)); }
        else {
          let i = this.q.length;
          while (i && this.q[i - 1].t > m.t) i--;
          this.q.splice(i, 0, m);
        }
      };
    }
    chan() { return { vol: 100, expr: 127, pan: 64, bend: 0, range: 2, sus: false, rpn: [127, 127], trim: 1, boost: 1 }; }
    release(v, r) {
      if (v.rel && !r) return;
      v.rel = Math.exp(-11.5 / (Math.max(r || v.p.rel, 0.03) * sampleRate));
    }
    run(e) {
      const c = this.ch[e.ch], mine = this.v.filter(v => v.ch === e.ch);
      if (e.type === 'on') {
        if (e.excl) mine.forEach(v => { if (v.p.excl === e.excl && v.born < currentFrame) this.release(v, 0.03); });
        if (this.v.length >= 128) {
          let k = 0;
          const score = v => (v.rel ? 0 : v.held ? 10 : 20) + v.env;
          this.v.forEach((v, i) => { if (score(v) < score(this.v[k])) k = i; });
          this.v.splice(k, 1);
        }
        c.boost = e.boost;
        this.v.push({ ch: e.ch, note: e.note, p: e, pos: e.start, n: 0, env: 0, rel: 0, off: false, held: false, born: currentFrame, z1: 0, z2: 0 });
      } else if (e.type === 'off') {
        mine.forEach(v => { if (v.note === e.a && !v.off) { v.off = true; if (c.sus) v.held = true; else this.release(v); } });
      } else if (e.type === 'pc') c.boost = e.boost;
      else if (e.type === 'bend') c.bend = (e.a - 8192) / 8192;
      else if (e.type === 'trim') c.trim = e.a;
      else if (e.type === 'cc') {
        const n = e.a, x = e.b;
        if (n === 7) c.vol = x;
        else if (n === 10) c.pan = x;
        else if (n === 11) c.expr = x;
        else if (n === 64) { c.sus = x >= 64; if (!c.sus) mine.forEach(v => { if (v.held) this.release(v); }); }
        else if (n === 101) c.rpn[0] = x;
        else if (n === 100) c.rpn[1] = x;
        else if (n === 6 && !c.rpn[0] && !c.rpn[1]) c.range = x;
        else if (n === 120 || n === 123) mine.forEach(v => this.release(v));
        else if (n === 121) { c.expr = 127; c.bend = 0; c.sus = false; }
      }
    }
    process(inputs, [out]) {
      const L = out[0], R = out[1] || out[0], len = L.length;
      const end = currentTime + len / sampleRate;
      while (this.q.length && this.q[0].t < end) this.run(this.q.shift());
      this.v = this.v.filter(v => this.render(v, L, R, len));
      return true;
    }
    // false を返したボイスは破棄する
    render(v, L, R, len) {
      const p = v.p, c = this.ch[v.ch], d = this.smp[p.id];
      if (!d) return false;
      const step = p.rate / sampleRate * Math.pow(2, (p.cents + c.bend * c.range * 100) / 1200);
      const gain = (c.vol / 127) ** 2 * (c.expr / 127) ** 2 * c.trim * c.boost * p.peak;
      const ang = (clamp(p.pan + (c.pan - 64) / 63, -1, 1) + 1) * Math.PI / 4;
      const gl = Math.cos(ang) * gain, gr = Math.sin(ang) * gain;
      let b0 = 0, a1 = 0, a2 = 0;
      const f = p.filter;
      if (f) {
        let cents = f.fc;
        if (f.env) {
          const t = v.n / sampleRate - f.delay;
          const k = t < 0 ? 0 : t < f.a ? t / f.a : t < f.a + f.h ? 1 : Math.max(f.s, 1 - (t - f.a - f.h) / f.d);
          cents += f.env * k;
        }
        const hz = clamp(8.176 * Math.pow(2, Math.min(cents, 13500) / 1200), 20, sampleRate * 0.45);
        const w = 2 * Math.PI * hz / sampleRate, al = Math.sin(w) / (2 * f.q), a0 = 1 + al;
        b0 = (1 - Math.cos(w)) / 2 / a0; a1 = -2 * Math.cos(w) / a0; a2 = (1 - al) / a0;
      }
      for (let i = 0; i < len; i++) {
        if (p.loop && v.pos >= p.le) v.pos = p.ls + (v.pos - p.ls) % (p.le - p.ls);
        const j = v.pos | 0;
        if (j >= d.length) return false;
        const next = p.loop && j + 1 >= p.le ? p.ls : j + 1;
        let x = d[j] + ((d[next] || 0) - d[j]) * (v.pos - j);
        if (f) {
          const y = b0 * x + v.z1;
          v.z1 = 2 * b0 * x - a1 * y + v.z2;
          v.z2 = b0 * x - a2 * y;
          x = y;
        }
        if (v.rel) v.env *= v.rel;
        else {
          const t = v.n / sampleRate - p.delay;
          if (t < 0) v.env = 0;
          else if (t < p.a) v.env = t / p.a;
          else if (t < p.a + p.h || !p.susCB) v.env = 1;
          else v.env = Math.pow(10, -Math.min(p.susCB, (t - p.a - p.h) / p.dc * 1000) / 200);
        }
        if (!Number.isFinite(x)) return false;
        L[i] += x * v.env * gl; R[i] += x * v.env * gr;
        v.pos += step; v.n++;
      }
      // 聞こえなくなったら終了
      return !(v.rel && v.env < 1e-5) && !(p.susCB >= 1000 && v.env < 1e-5 && v.n / sampleRate > p.delay + p.a);
    }
  });
}

class Synth {
  // AudioWorklet を読み込んでから使う
  static async load(ctx) {
    if (!ctx.audioWorklet) throw new Error('https か localhost で開いてください(AudioWorkletが使えません)');
    const url = URL.createObjectURL(new Blob([`(${sfWorklet})()`], { type: 'text/javascript' }));
    try { await ctx.audioWorklet.addModule(url); } finally { URL.revokeObjectURL(url); }
  }
  constructor(ctx) {
    this.ctx = ctx; this._sf = null; this.sent = new Set();
    this.node = new AudioWorkletNode(ctx, 'sf2', { numberOfInputs: 0, outputChannelCount: [2] });
    this.master = ctx.createGain();
    this.low = ctx.createBiquadFilter();
    this.low.type = 'lowshelf'; this.low.frequency.value = 200; this.low.gain.value = 6;
    const comp = ctx.createDynamicsCompressor();
    comp.threshold.value = -6; comp.knee.value = 10; comp.ratio.value = 4;
    comp.attack.value = 0.003; comp.release.value = 0.25;
    this.node.connect(this.master); this.master.connect(this.low); this.low.connect(comp); comp.connect(ctx.destination);
    this.ch = Array.from({ length: 16 }, () => ({ bank: 0, prog: 0 }));
  }
  get sf() { return this._sf; }
  set sf(x) {
    if (x === this._sf) return;
    this._sf = x; this.sent.clear(); this.post({ type: 'clear' });
  }
  post(m) { this.node.port.postMessage(m); }
  setBass(db) { this.low.gain.value = db; }
  setVolume(x) { this.master.gain.value = x; }
  setTrim(ch, a) { this.post({ type: 'trim', ch, a, t: 0 }); }
  chanApply() {}
  reset() { this.ch.forEach(c => { c.bank = 0; c.prog = 0; }); this.post({ type: 'reset' }); }
  stopAll() { this.post({ type: 'stop' }); }
  boost(i) { const p = this.ch[i].prog; return i !== 9 && p >= 32 && p < 40 ? 1.6 : 1; }

  handle(e, when) {
    const c = this.ch[e.ch], t = when || 0;
    if (e.type === 'on') return this.noteOn(e.ch, e.a, e.b, t);
    if (e.type === 'pc') c.prog = e.a;
    if (e.type === 'cc' && e.a === 0) c.bank = e.b;
    this.post({ type: e.type, ch: e.ch, a: e.a, b: e.b, t, boost: this.boost(e.ch) });
  }

  noteOn(ch, note, vel, t) {
    if (!this.sf) return;
    const c = this.ch[ch], preset = this.sf.find(ch === 9 ? 128 : c.bank, c.prog);
    if (!preset) return;
    for (const r of this.sf.regions(preset)) {
      if (note < r.k0 || note > r.k1 || vel < r.v0 || vel > r.v1) continue;
      const g = r.g, sm = this.sf.sample(r.si), s = sm.s;
      if (!this.sent.has(r.si)) { this.post({ type: 'sample', id: r.si, data: sm.data }); this.sent.add(r.si); }
      const root = g.root >= 0 ? g.root : (s.pitch > 127 ? 60 : s.pitch);
      const ls = s.sLoop - s.start + g[2] + g[45] * 32768, le = s.eLoop - s.start + g[3] + g[50] * 32768;
      let att = g[48] * SF_ATTEN_SCALE + g[9] / 2;
      for (const m of r.velMods) att += modCB(m, vel);
      const kn = 60 - note;
      let filter = null;
      if (g[8] < 13500 || g[11]) {
        filter = { fc: g[8], env: g[11], q: Math.pow(10, (clamp(g[9] / 10, 0, 24) - 3.01) / 20),
          delay: tc(g[25]), a: tc(g[26]), h: tc(g[27]), d: tc(g[28]), s: 1 - clamp(g[29], 0, 1000) / 1000 };
      }
      this.post({
        type: 'on', ch, note, t, id: r.si, rate: sm.rate, filter, excl: g.excl, boost: this.boost(ch),
        cents: (note - root) * g[56] + g[51] * 100 + g[52] + s.corr,
        start: Math.max(0, g[0] + g[4] * 32768),
        loop: ((g.mode & 3) === 1 || (g.mode & 3) === 3) && ls >= 0 && le > ls && le <= sm.data.length, ls, le,
        peak: Math.pow(10, -clamp(att, 0, 1440) / 200), pan: clamp(g[17] / 500, -1, 1),
        delay: tc(g[33]), a: Math.max(tc(g[34]), 0.003), h: tc(g[35] + g[39] * kn), dc: tc(g[36] + g[40] * kn),
        susCB: clamp(g[37], 0, 1440), rel: tc(g[38]),
      });
    }
  }
}