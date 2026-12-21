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

  sample(ctx, i) {
    if (this.cache[i]) return this.cache[i];
    const s = this.shdr[i], n = Math.max(1, s.end - s.start);
    const f = new Float32Array(n);
    const pcm = this.pcm, lsb = this.lsb;
    for (let j = 0; j < n; j++) {
      const k = s.start + j;
      f[j] = ((pcm[k] || 0) + (lsb ? lsb[k] / 256 : 0)) / 32768;
    }
    const rate = clamp(s.rate, 8000, 96000);
    const b = ctx.createBuffer(1, n, rate);
    b.copyToChannel(f, 0);
    return (this.cache[i] = { b, rate, s });
  }
}

class Chan {
  constructor() { this.reset(); }
  reset() {
    this.prog = 0; this.bank = 0; this.vol = 100; this.expr = 127; this.pan = 64;
    this.bend = 0; this.range = 2; this.sus = false; this.rpn = [127, 127];
    this.voices = new Set();
  }
}

class Synth {
  constructor(ctx) {
    this.ctx = ctx; this.sf = null;
    this.master = ctx.createGain();
    const comp = ctx.createDynamicsCompressor();
    // 既定値(-24dB / 12:1)は強く潰れてパート間のバランスが崩れるため、リミッター的に緩く設定
    comp.threshold.value = -6; comp.knee.value = 10; comp.ratio.value = 4;
    comp.attack.value = 0.003; comp.release.value = 0.25;
    // 低音の調整(200Hz以下を持ち上げる)
    this.low = ctx.createBiquadFilter();
    this.low.type = 'lowshelf'; this.low.frequency.value = 200; this.low.gain.value = 6;
    this.master.connect(this.low); this.low.connect(comp); comp.connect(ctx.destination);
    this.bassBoost = 1.6; // ベース(GM 33〜40番)の持ち上げ(約+4dB)
    this.trim = new Array(16).fill(1); // パート別ミキサー(0〜1.5)
    this.ch = []; this.nodes = [];
    this.live = new Set();  // 鳴っているボイス(古い順)
    this.tails = new Set(); // 余韻(リリース中)のボイス
    this.maxLive = 96; this.maxTails = 64;
    this.slot = -1; this.slotCount = 0; this.slotKeys = new Set();
    for (let i = 0; i < 16; i++) {
      const g = ctx.createGain(), p = ctx.createStereoPanner();
      g.connect(p); p.connect(this.master);
      this.nodes.push({ g, p });
      this.ch.push(new Chan());
    }
  }
  setBass(db) { this.low.gain.value = db; }
  setVolume(x) { this.master.gain.value = x; }
  setTrim(i, x) {
    this.trim[i] = x;
    const n = this.nodes[i].g.gain, now = this.ctx.currentTime;
    n.cancelScheduledValues(now);
    this.chanApply(i, now);
  }

  chanApply(i, when) {
    if (when === null) return; // シーク中は状態だけ更新
    const c = this.ch[i], n = this.nodes[i];
    n.g.gain.setValueAtTime(Math.pow(c.vol / 127, 2) * Math.pow(c.expr / 127, 2) * this.trim[i] * (i !== 9 && c.prog >= 32 && c.prog < 40 ? this.bassBoost : 1), when);
    n.p.pan.setValueAtTime(clamp((c.pan - 64) / 63, -1, 1), when);
  }

  // 全チャンネルの状態と音を初期化
  reset() {
    const now = this.ctx.currentTime;
    this.stopAll(now);
    this.ch.forEach((c, i) => { c.reset(); this.chanApply(i, now); });
  }

  stopAll(when) {
    for (const c of this.ch) {
      for (const v of [...c.voices]) this.release(v, when, 0.05);
      c.voices.clear();
    }
  }

  handle(e, when) {
    const c = this.ch[e.ch];
    switch (e.type) {
      case 'on': this.noteOn(e.ch, e.a, e.b, when); break;
      case 'off': this.noteOff(e.ch, e.a, when); break;
      case 'pc': c.prog = e.a; this.chanApply(e.ch, when); break;
      case 'bend':
        c.bend = (e.a - 8192) / 8192;
        if (when !== null) for (const v of c.voices) v.src.detune.setValueAtTime(v.cents + c.bend * c.range * 100, when);
        break;
      case 'cc': this.cc(e.ch, e.a, e.b, when); break;
    }
  }

  cc(i, n, val, when) {
    const c = this.ch[i];
    switch (n) {
      case 0: c.bank = val; break;
      case 7: c.vol = val; this.chanApply(i, when); break;
      case 10: c.pan = val; this.chanApply(i, when); break;
      case 11: c.expr = val; this.chanApply(i, when); break;
      case 64:
        c.sus = val >= 64;
        if (!c.sus) for (const v of [...c.voices]) if (v.held) this.release(v, when);
        break;
      case 101: c.rpn[0] = val; break;
      case 100: c.rpn[1] = val; break;
      case 6: if (c.rpn[0] === 0 && c.rpn[1] === 0) c.range = val; break;
      case 120: case 123:
        for (const v of [...c.voices]) this.release(v, when);
        break;
      case 121: c.expr = 127; c.bend = 0; c.sus = false; this.chanApply(i, when); break;
    }
  }

  noteOn(i, note, vel, when) {
    if (!this.sf) return;
    // 10msごとの発音数を制限し、同じ音の重なりは1つにする(ノードを作る前に間引く)
    const slot = Math.floor(when * 100), key = i * 128 + note;
    if (slot !== this.slot) { this.slot = slot; this.slotCount = 0; this.slotKeys.clear(); }
    if (this.slotCount >= 24 || this.slotKeys.has(key)) return;
    this.slotCount++; this.slotKeys.add(key);
    const c = this.ch[i];
    const p = this.sf.find(i === 9 ? 128 : c.bank, c.prog);
    if (!p) return;
    for (const r of this.sf.regions(p)) {
      if (note < r.k0 || note > r.k1 || vel < r.v0 || vel > r.v1) continue;
      this.voice(i, c, r, note, vel, when);
    }
    while (this.live.size > this.maxLive) {
      let old;
      for (const v of this.live) if (v.note >= 48 || v.c === this.ch[9]) { old = v; break; }
      this.release(old || this.live.values().next().value, when, 0.03);
    }
  }

  voice(i, c, r, note, vel, t) {
    const ctx = this.ctx, g = r.g, sm = this.sf.sample(ctx, r.si), s = sm.s;
    if (g.excl) for (const v of [...c.voices]) if (v.excl === g.excl) this.release(v, t, 0.03);

    const src = ctx.createBufferSource();
    src.buffer = sm.b;
    const root = g.root >= 0 ? g.root : (s.pitch > 127 ? 60 : s.pitch);
    const cents = (note - root) * g[56] + g[51] * 100 + g[52] + s.corr;
    src.detune.value = cents + c.bend * c.range * 100;

    const loopOn = (g.mode & 3) === 1 || (g.mode & 3) === 3;
    if (loopOn) {
      const ls = (s.sLoop - s.start + g[2] + g[45] * 32768) / sm.rate;
      const le = (s.eLoop - s.start + g[3] + g[50] * 32768) / sm.rate;
      if (le > ls) { src.loop = true; src.loopStart = ls; src.loopEnd = le; }
    }

    let tail = src;
    const fc = g[8]; // velocity→Fcの既定モジュレータは弱音がこもるため適用しない
    if (fc < 13500 || g[11]) {
      const f = ctx.createBiquadFilter();
      f.type = 'lowpass';
      const hz = x => clamp(8.176 * tc(Math.min(x, 13500)), 20, 20000);
      f.frequency.value = hz(fc);
      if (g[11]) { // モジュレーションエンベロープでフィルターを開閉する
        const t1 = t + tc(g[25]), t2 = t1 + tc(g[26]), t3 = t2 + tc(g[27]);
        const s = 1 - clamp(g[29], 0, 1000) / 1000;
        f.frequency.setValueAtTime(hz(fc), t1);
        f.frequency.exponentialRampToValueAtTime(hz(fc + g[11]), t2);
        f.frequency.setValueAtTime(hz(fc + g[11]), t3);
        f.frequency.exponentialRampToValueAtTime(hz(fc + g[11] * s), t3 + Math.max(0.001, tc(g[28]) * (1 - s)));
      }
      f.Q.value = clamp(g[9] / 10, 0, 96) - 3.01; // Web AudioのlowpassのQはdB単位
      src.connect(f); tail = f;
    }
    const env = ctx.createGain();
    tail.connect(env);
    // 中央の音も必ずパンナーを通し、パート間の音量基準を揃える
    const out = ctx.createStereoPanner();
    out.pan.value = clamp(g[17] / 500, -1, 1);
    env.connect(out);
    out.connect(this.nodes[i].g);

    // 音量エンベロープ (Delay / Attack / Hold / Decay / Sustain)
    // initialAttenuation は EMU10K1 互換の 0.4 倍スケールで解釈する(FluidSynth等と同じ)。
    // 等倍だと、減衰値の大きい音色(ピアノやサックス等)が極端に小さくなる。
    let att = g[48] * SF_ATTEN_SCALE + g[9] / 2; // レゾナンス分はQの半分だけ下げる
    for (const m of r.velMods) att += modCB(m, vel);
    const peak = Math.pow(10, -clamp(att, 0, 1440) / 200);
    const kn = 60 - note; // keynumToVolEnvHold/Decay (仕様 8.1.2: 1キーあたりのタイムセント)
    const d = tc(g[33]), a = Math.max(tc(g[34]), 0.003), h = tc(g[35] + g[39] * kn), dc = tc(g[36] + g[40] * kn);
    const susCB = clamp(g[37], 0, 1440), sus = Math.pow(10, -susCB / 200);
    env.gain.setValueAtTime(0, t);
    env.gain.setValueAtTime(0, t + d);
    env.gain.linearRampToValueAtTime(peak, t + d + a);
    // decay は「100dB下がる時間」= dc。サスティンレベルまでは dc * susCB/1000 秒でdB一定速度に減衰
    env.gain.setValueAtTime(peak, t + d + a + h); // ホールド中は音量を保つ
    if (susCB > 0) env.gain.exponentialRampToValueAtTime(peak * sus, t + d + a + h + dc * susCB / 1000);

    const v = { c, src, env, note, cents, excl: g.excl, rel: tc(g[38]), held: false, off: false, done: false };
    src.onended = () => { c.voices.delete(v); this.live.delete(v); this.tails.delete(v); try { out.disconnect(); } catch (e) {} };
    src.start(t, Math.max(0, (g[0] + g[4] * 32768) / sm.rate));
    c.voices.add(v); this.live.add(v);
  }

  noteOff(i, note, when) {
    const c = this.ch[i];
    for (const v of [...c.voices]) {
      if (v.note !== note || v.off) continue;
      v.off = true;
      if (c.sus) v.held = true; else this.release(v, when);
    }
  }

  release(v, when, forceRel) {
    if (v.done) return;
    v.done = true;
    this.live.delete(v); this.tails.add(v);
    const r = Math.max(forceRel || v.rel, 0.03), p = v.env.gain;
    if (p.cancelAndHoldAtTime) p.cancelAndHoldAtTime(when); else p.cancelScheduledValues(when);
    // release は「100dB下がる時間」= r。時定数 r/ln(1e5) で dB 一定速度になる
    p.setTargetAtTime(0, when, r / 11.5);
    try { v.src.stop(when + r + 0.05); } catch (e) {}
    // 余韻が溜まりすぎたら古いものから打ち切る
    while (this.tails.size > this.maxTails) {
      const old = this.tails.values().next().value;
      this.tails.delete(old); old.c.voices.delete(old);
      try { old.src.stop(when + 0.01); } catch (e) {}
    }
  }
}