// 標準MIDIファイル(SMF)パーサー。テンポマップ対応で、イベントを秒単位に変換する。
let midiData = null;

function readAscii(view, offset, length) {
  let s = '';
  for (let i = 0; i < length; i++) s += String.fromCharCode(view.getUint8(offset + i));
  return s;
}

function readVLQ(view, offset) {
  let value = 0, byte;
  do {
    byte = view.getUint8(offset++);
    value = (value * 128) + (byte & 0x7F);
  } while (byte & 0x80 && offset < view.byteLength);
  return { value, nextOffset: offset };
}

// 戻り値: { events, notes, duration, trackCount, division }
// events: {t, tick, ch, type:'on'|'off'|'cc'|'pc'|'bend', a, b}
function midi(view) {
  if (view.byteLength < 14 || readAscii(view, 0, 4) !== 'MThd') {
    throw new Error('MIDIファイルではありません');
  }
  const headerLength = view.getUint32(4);
  const trackCount = view.getUint16(10);
  const division = view.getUint16(12);
  let offset = 8 + headerLength;

  const raw = [];
  const tempos = [];

  for (let t = 0; t < trackCount && offset + 8 <= view.byteLength; t++) {
    const id = readAscii(view, offset, 4);
    const len = view.getUint32(offset + 4);
    offset += 8;
    const end = Math.min(offset + len, view.byteLength);
    if (id !== 'MTrk') { offset = end; continue; }

    let tick = 0, running = 0;
    while (offset < end) {
      const d = readVLQ(view, offset);
      tick += d.value;
      offset = d.nextOffset;

      let st = view.getUint8(offset);
      if (st < 0x80) {
        st = running;
        if (!st) break; // 壊れたデータ
      } else {
        offset++;
        running = st < 0xF0 ? st : 0;
      }
      const ty = st & 0xF0, ch = st & 15;

      if (st === 0xFF) {
        const mt = view.getUint8(offset++);
        const l = readVLQ(view, offset);
        offset = l.nextOffset;
        if (mt === 0x51 && l.value === 3) {
          tempos.push({ tick, mpq: (view.getUint8(offset) << 16) | (view.getUint8(offset + 1) << 8) | view.getUint8(offset + 2) });
        }
        offset += l.value;
        if (mt === 0x2F) offset = end;
      } else if (st === 0xF0 || st === 0xF7) {
        const l = readVLQ(view, offset);
        offset = l.nextOffset + l.value;
      } else if (ty === 0x80 || ty === 0x90) {
        const a = view.getUint8(offset++), b = view.getUint8(offset++);
        raw.push({ tick, ch, type: (ty === 0x90 && b > 0) ? 'on' : 'off', a, b });
      } else if (ty === 0xB0) {
        raw.push({ tick, ch, type: 'cc', a: view.getUint8(offset++), b: view.getUint8(offset++) });
      } else if (ty === 0xC0) {
        raw.push({ tick, ch, type: 'pc', a: view.getUint8(offset++), b: 0 });
      } else if (ty === 0xE0) {
        const lo = view.getUint8(offset++), hi = view.getUint8(offset++);
        raw.push({ tick, ch, type: 'bend', a: (hi << 7) | lo, b: 0 });
      } else if (ty === 0xA0) {
        offset += 2;
      } else if (ty === 0xD0) {
        offset += 1;
      } else {
        break;
      }
    }
    offset = end;
  }

  // ---- tick → 秒 ----
  let segs; // {tick, sec, spt}
  if (division & 0x8000) {
    const fps = 256 - (division >> 8), sub = division & 0xFF;
    segs = [{ tick: 0, sec: 0, spt: 1 / (fps * sub) }];
  } else {
    const tpq = division || 480;
    tempos.sort((x, y) => x.tick - y.tick);
    segs = [{ tick: 0, sec: 0, spt: 0.5 / tpq }];
    for (const tp of tempos) {
      const last = segs[segs.length - 1];
      const spt = tp.mpq / 1e6 / tpq;
      if (tp.tick === last.tick) { last.spt = spt; continue; }
      segs.push({ tick: tp.tick, sec: last.sec + (tp.tick - last.tick) * last.spt, spt });
    }
  }

  // 同時刻の順序: 設定 → ノートオフ → ノートオン(ソートは1回だけ)
  const pri = { pc: 0, cc: 1, bend: 1, off: 2, on: 3 };
  raw.sort((x, y) => x.tick - y.tick || pri[x.type] - pri[y.type]);
  let si = 0;
  for (const e of raw) {
    while (si + 1 < segs.length && segs[si + 1].tick <= e.tick) si++;
    e.t = segs[si].sec + (e.tick - segs[si].tick) * segs[si].spt;
  }

  // ---- ノートの対応付け(ピアノロール用) ----
  const notes = [], open = new Map();
  let maxT = 0;
  for (const e of raw) {
    if (e.t > maxT) maxT = e.t;
    const key = e.ch * 128 + e.a;
    if (e.type === 'on') {
      if (!open.has(key)) open.set(key, { a: [], i: 0 });
      open.get(key).a.push({ t: e.t, ch: e.ch, note: e.a, vel: e.b });
    } else if (e.type === 'off') {
      const q = open.get(key);
      if (q && q.i < q.a.length) { const n = q.a[q.i++]; n.end = e.t; notes.push(n); }
    }
  }
  for (const q of open.values()) for (let i = q.i; i < q.a.length; i++) { q.a[i].end = maxT; notes.push(q.a[i]); }
  notes.sort((x, y) => x.t - y.t);

  midiData = { events: raw, notes, duration: maxT, trackCount, division };
  return midiData;
}