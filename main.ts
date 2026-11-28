// PNG lossless re-encoder: colour-type reduction, per-row filter choice,
// zlib level 9 final. Deterministic; builtins only.
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- CRC32 / PNG assembly ----------
const CRC_TABLE: Int32Array = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0); out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2); out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width); v.setUint32(4, height);
  d[8] = 8; d[9] = colourType;
  return d;
}

// ---------- PNG decode to RGBA ----------
const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
interface Decoded { width: number; height: number; rgba: Uint8Array }
function decodePng(bytes: Uint8Array): Decoded {
  if (bytes.length < 8) throw new Error('short png');
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIG[i]) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header: { width: number; height: number; colourType: number } | null = null;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  if (!header || !ended || idat.length === 0) throw new Error('incomplete png');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('inflate length mismatch');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    } else throw new Error('bad filter ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (!palette) throw new Error('palette missing');
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------- filters ----------
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
type Choice = number | 'minsum' | 'pairs' | 'brute';
function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: Choice, raw?: Uint8Array): Uint8Array {
  const stride = width * bpp;
  const out = raw ?? new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      out[at] = choice;
      filterRow(choice, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = out.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    out.set(trial[type], at);
  }
  return out;
}

// ---------- analysis / forms ----------
interface Colour { r: number; g: number; b: number; a: number; word: number; count: number }
function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (((rgba[d] * 256 + rgba[d + 1]) * 256 + rgba[d + 2]) * 256 + rgba[d + 3]) >>> 0;
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours: Colour[] = [];
  for (const [word, count] of counts) {
    colours.push({
      r: (word >>> 24) & 0xff, g: (word >>> 16) & 0xff, b: (word >>> 8) & 0xff, a: word & 0xff,
      word, count,
    });
  }
  return { opaque, grey, colours };
}
function transparentKey(rgba: Uint8Array): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  return key;
}
function paletteOrder(colours: Colour[], order: string): Colour[] {
  const lum = (c: Colour): number => 299 * c.r + 587 * c.g + 114 * c.b;
  return [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}
interface Form { colourType: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; filters: Choice[] }
function paletteForm(rgba: Uint8Array, colours: Colour[], order: string): Form {
  const entries = paletteOrder(colours, order);
  const index = new Map<number, number>(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const w = (((rgba[d] * 256 + rgba[d + 1]) * 256 + rgba[d + 2]) * 256 + rgba[d + 3]) >>> 0;
    indices[i] = index.get(w) as number;
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns, filters: [] };
}
function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba.slice();
  if (ct === 0) { const s = new Uint8Array(n); for (let i = 0; i < n; i++) s[i] = rgba[i * 4]; return s; }
  if (ct === 2) { const s = new Uint8Array(n * 3); for (let i = 0, d = 0; i < n; i++, d += 4) { s[i * 3] = rgba[d]; s[i * 3 + 1] = rgba[d + 1]; s[i * 3 + 2] = rgba[d + 2]; } return s; }
  const s = new Uint8Array(n * 2);
  for (let i = 0, d = 0; i < n; i++, d += 4) { s[i * 2] = rgba[d]; s[i * 2 + 1] = rgba[d + 3]; }
  return s;
}
const FILTERS_CHANNELS: Choice[] = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    const pc: Form = paletteForm(rgba, colours, 'count');
    pc.filters = [0];
    forms.push(pc);
    const pl: Form = paletteForm(rgba, colours, 'luminance');
    pl.filters = [0, 'minsum', 'brute'];
    forms.push(pl);
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ({ 0: 1, 2: 3, 4: 2, 6: 4 } as Record<number, number>)[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}
function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}
function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- custom DEFLATE (optimal-parse LZ77 + dynamic Huffman) ----------
// Length / distance base tables (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
function lenSymbol(len: number): number {
  for (let i = 28; i >= 0; i--) if (len >= LEN_BASE[i]) return 257 + i;
  return 257;
}
function distSymbol(dist: number): number {
  for (let i = 29; i >= 0; i--) if (dist >= DIST_BASE[i]) return i;
  return 0;
}
// Fixed-Huffman bit costs (used for the first parse pass).
const FIXED_LIT_BITS: Uint8Array = (() => {
  const b = new Uint8Array(288);
  for (let i = 0; i < 144; i++) b[i] = 8;
  for (let i = 144; i < 256; i++) b[i] = 9;
  for (let i = 256; i < 280; i++) b[i] = 7;
  for (let i = 280; i < 288; i++) b[i] = 8;
  return b;
})();

class BitWriter {
  buf: Uint8Array;
  pos: number;
  bitBuf: number;
  bitCnt: number;
  constructor(capacity: number) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0; this.bitBuf = 0; this.bitCnt = 0;
  }
  grow(n: number): void {
    if (this.pos + 4 + n > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.pos + n + 1024));
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  writeBits(value: number, count: number): void {
    this.bitBuf |= (value & ((count === 32 ? 0xffffffff : (1 << count) - 1))) << this.bitCnt;
    this.bitCnt += count;
    while (this.bitCnt >= 8) {
      this.grow(1);
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeCode(code: number, len: number): void { this.writeBits(code, len); }
  flush(): void {
    if (this.bitCnt > 0) {
      this.grow(1);
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0; this.bitCnt = 0;
    }
  }
  bytes(): Uint8Array { return this.buf.subarray(0, this.pos); }
}

// Length-limited Huffman lengths: heap Huffman + zlib-style overflow fix,
// then reassign shortest lengths to the most frequent symbols.
function huffmanLengths(freq: Uint32Array, maxBits: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  // Heap of tree nodes: pool arrays.
  const nf: number[] = []; const nl: number[] = []; const nr: number[] = []; const ns: number[] = [];
  const heap: number[] = [];
  const cmp = (a: number, b: number): number => (nf[a] - nf[b]) || (a - b);
  const push = (id: number): void => {
    heap.push(id);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (cmp(heap[i], heap[p]) >= 0) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t; i = p;
    }
  };
  const pop = (): number => {
    const top = heap[0];
    const last = heap.pop() as number;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t; i = m;
      }
    }
    return top;
  };
  for (const s of syms) { nf.push(freq[s]); nl.push(-1); nr.push(-1); ns.push(s); push(nf.length - 1); }
  while (heap.length > 1) {
    const a = pop(), b = pop();
    nf.push(nf[a] + nf[b]); nl.push(a); nr.push(b); ns.push(-1);
    push(nf.length - 1);
  }
  const root = heap[0];
  // Depths by iterative stack.
  const stack: number[] = [root];
  const dep: number[] = [0];
  while (stack.length > 0) {
    const id = stack.pop() as number;
    const d = dep.pop() as number;
    if (ns[id] >= 0) lengths[ns[id]] = d;
    else { stack.push(nl[id]); dep.push(d + 1); stack.push(nr[id]); dep.push(d + 1); }
  }
  // Overflow fix (zlib gen_bitlen).
  const blCount = new Array<number>(maxBits + 1).fill(0);
  let overflow = 0;
  for (const s of syms) {
    const l = lengths[s];
    if (l > maxBits) { overflow++; blCount[maxBits]++; } else blCount[l]++;
  }
  if (overflow > 0) {
    do {
      let m = maxBits - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    } while (overflow > 0);
    // Reassign: most frequent symbols get the shortest lengths.
    const order = [...syms].sort((a, b) => (freq[b] - freq[a]) || (a - b));
    let k = 0;
    for (let bits = 1; bits <= maxBits; bits++) {
      for (let j = 0; j < blCount[bits]; j++) lengths[order[k++]] = bits;
    }
  }
  return lengths;
}
function canonicalCodes(lengths: Uint8Array): Uint32Array {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Array<number>(maxLen + 1).fill(0);
  for (let i = 0; i < lengths.length; i++) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Array<number>(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l !== 0) codes[i] = nextCode[l]++;
  }
  return codes;
}
// Reverse bits (DEFLATE codes are packed MSB-first within the code).
function revBits(code: number, len: number): number {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

interface Op { lit: number; len: number; dist: number } // lit>=0 literal; else match len/dist
const CHAIN_LIMIT = 1024;
const NICE_LEN = 64;
const BLOCK_SIZE = 262144;
// Cost of a match under a Huffman table (len symbol + extra bits, dist symbol + extra).
function matchCost(len: number, dist: number, litBits: Uint8Array, distBits: Uint8Array): number {
  const ls = lenSymbol(len);
  return litBits[ls] + LEN_EXTRA[ls - 257] + distBits[distSymbol(dist)] + DIST_EXTRA[distSymbol(dist)];
}
function lenCost(len: number, litBits: Uint8Array): number {
  const ls = lenSymbol(len);
  return litBits[ls] + LEN_EXTRA[ls - 257];
}
const FIXED_DIST_BITS: Uint8Array = (() => { const b = new Uint8Array(30); b.fill(5); return b; })();

function parseBlock(data: Uint8Array, start: number, end: number, litFreq: Uint32Array, distFreq: Uint32Array, litBits: Uint8Array, distBits: Uint8Array, rowLen: number): Op[] {
  let minDistBits = 15;
  for (let i = 0; i < 30; i++) if (distBits[i] > 0 && distBits[i] < minDistBits) minDistBits = distBits[i];
  const ops: Op[] = [];
  const len = end - start;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(len);
  const inserted = new Uint8Array(len);
  const hashAt = (p: number): number => ((data[start + p] << 10) ^ (data[start + p + 1] << 5) ^ data[start + p + 2]) & 32767;
  const insert = (p: number): void => {
    if (p + 3 > len || inserted[p]) return;
    inserted[p] = 1;
    const h = hashAt(p);
    prev[p] = head[h];
    head[h] = p;
  };
  // Best match by cost per covered byte (fixed-Huffman costs): a slightly
  // shorter match at a near distance beats a longer one far away.
  const findMatch = (p: number): { len: number; dist: number; cpb: number } => {
    if (p + 3 > len) return { len: 0, dist: 0, cpb: Infinity };
    insert(p);
    const base = start + p;
    const maxLen = Math.min(258, len - p);
    let bestLen = 0;
    let bestDist = 0;
    let bestCpb = Infinity;
    let need = 3; // a candidate must reach this length to possibly beat bestCpb
    // Rows repeat: check the same column in the rows above first (their
    // distance is a multiple of the filtered row length). These are the
    // matches a long hash chain would find, without walking the chain.
    if (rowLen > 0) {
      for (let k = 1; k * rowLen <= p && k * rowLen <= 32768; k++) {
        const cand0 = p - k * rowLen;
        if (need <= maxLen && data[start + cand0 + need - 1] === data[base + need - 1]) {
          let l = 0;
          while (l < maxLen && data[start + cand0 + l] === data[base + l]) l++;
          if (l >= 3) {
            const cpb = matchCost(l, k * rowLen, litBits, distBits) / l;
            if (cpb < bestCpb || (cpb === bestCpb && l > bestLen)) {
              bestCpb = cpb; bestLen = l; bestDist = k * rowLen;
              need = 3;
              while (need <= 258 && (lenCost(need, litBits) + minDistBits) / need >= bestCpb) need++;
              if (need > maxLen) break;
            }
          }
        }
      }
    }
    let cand = prev[p];
    let chain = 0;
    while (cand >= 0 && p - cand <= 32768 && chain < CHAIN_LIMIT) {
      if (need <= maxLen && data[start + cand + need - 1] === data[base + need - 1]) {
        let l = 0;
        while (l < maxLen && data[start + cand + l] === data[base + l]) l++;
        if (l >= 3) {
          const d = p - cand;
          const cpb = matchCost(l, d, litBits, distBits) / l;
          if (cpb < bestCpb || (cpb === bestCpb && l > bestLen)) {
            bestCpb = cpb; bestLen = l; bestDist = d;
            need = 3;
            while (need <= 258 && (lenCost(need, litBits) + minDistBits) / need >= bestCpb) need++;
            if (need > maxLen) break;
          }
        }
      }
      cand = prev[cand];
      chain++;
    }
    return { len: bestLen, dist: bestDist, cpb: bestCpb };
  };
  let pos = 0;
  let cur = findMatch(0);
  while (pos < len) {
    if (cur.len === 0) {
      const v = data[start + pos];
      ops.push({ lit: v, len: 0, dist: 0 });
      litFreq[v]++;
      pos++;
      if (pos < len) cur = findMatch(pos);
      continue;
    }
    if (cur.len >= NICE_LEN) {
      ops.push({ lit: -1, len: cur.len, dist: cur.dist });
      const ls = lenSymbol(cur.len); litFreq[ls]++;
      const ds = distSymbol(cur.dist); distFreq[ds]++;
      for (let k = 1; k < cur.len; k++) insert(pos + k);
      pos += cur.len;
      if (pos < len) cur = findMatch(pos);
      continue;
    }
    const nxt = pos + 1 < len ? findMatch(pos + 1) : { len: 0, dist: 0, cpb: Infinity };
    // Defer to the next position when literal + its match is cheaper per byte.
    let defer = false;
    if (nxt.len > 0) {
      const altCpb = (litBits[data[start + pos]] + matchCost(nxt.len, nxt.dist, litBits, distBits)) / (nxt.len + 1);
      if (altCpb < cur.cpb) defer = true;
    }
    if (defer) {
      const v = data[start + pos];
      ops.push({ lit: v, len: 0, dist: 0 });
      litFreq[v]++;
      pos++;
      cur = nxt;
    } else {
      ops.push({ lit: -1, len: cur.len, dist: cur.dist });
      const ls = lenSymbol(cur.len); litFreq[ls]++;
      const ds = distSymbol(cur.dist); distFreq[ds]++;
      for (let k = 1; k < cur.len; k++) insert(pos + k);
      pos += cur.len;
      if (pos < len) cur = findMatch(pos);
    }
  }
  litFreq[256]++;
  return ops;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function emitBlock(w: BitWriter, data: Uint8Array, start: number, end: number, last: boolean, rowLen: number): void {
  // One parse with fixed-Huffman costs; the dynamic table is built from
  // the parse's own frequencies.
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  const ops = parseBlock(data, start, end, litFreq, distFreq, FIXED_LIT_BITS, FIXED_DIST_BITS, rowLen);
  // Dynamic Huffman lengths.
  let litLen = huffmanLengths(litFreq, 15);
  let distLen = huffmanLengths(distFreq, 15);
  // Ensure at least two litlen codes and one/two dist codes.
  let litUsed = 0;
  for (let i = 0; i < 288; i++) if (litLen[i] > 0) litUsed++;
  if (litUsed < 2) { litLen[256] = 1; litLen[0] = 1; }
  let distUsed = 0;
  for (let i = 0; i < 30; i++) if (distLen[i] > 0) distUsed++;
  if (distUsed === 0) { distLen[0] = 1; distLen[1] = 1; }
  else if (distUsed === 1) {
    // A single distance code is fine for inflate, but keep two for safety.
    for (let i = 0; i < 30; i++) if (distLen[i] === 0) { distLen[i] = 1; break; }
  }
  let hlit = 29;
  for (let i = 288; i > 29; i--) if (litLen[i - 1] > 0) { hlit = i; break; }
  // hlit is count of litlen codes; must be >= 257.
  let hdist = 1;
  for (let i = 30; i > 1; i--) if (distLen[i - 1] > 0) { hdist = i; break; }
  // Code-length alphabet: RLE-encode the lit+dist lengths.
  const seq: number[] = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const clSyms: number[] = [];
  const clExtra: number[] = [];
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); clSyms.push(18); clExtra.push(take - 11); r -= take; }
        if (r >= 3) { clSyms.push(17); clExtra.push(r - 3); r = 0; }
        while (r > 0) { clSyms.push(0); clExtra.push(0); r--; }
      } else {
        clSyms.push(v); clExtra.push(0);
        let r = run - 1;
        while (r >= 3) { const take = Math.min(r, 6); clSyms.push(16); clExtra.push(take - 3); r -= take; }
        while (r > 0) { clSyms.push(v); clExtra.push(0); r--; }
      }
      i += run;
    }
  }
  const clFreq = new Uint32Array(19);
  for (const s of clSyms) clFreq[s]++;
  let clLen = huffmanLengths(clFreq, 7);
  let clUsed = 0;
  for (let i = 0; i < 19; i++) if (clLen[i] > 0) clUsed++;
  if (clUsed === 1) {
    // Give an unused symbol a 1-bit code so the code is complete.
    for (let i = 0; i < 19; i++) if (clLen[i] === 0) { clLen[i] = 1; break; }
  }
  let hclen = 4;
  for (let i = 19; i > 4; i--) if (clLen[CL_ORDER[i - 1]] > 0) { hclen = i; break; }
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  const clCode = canonicalCodes(clLen);
  // Header.
  w.writeBits(last ? 1 : 0, 1);
  w.writeBits(2, 2); // dynamic
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.writeBits(clLen[CL_ORDER[i]], 3);
  const clExtraBits = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7];
  for (let i = 0; i < clSyms.length; i++) {
    const s = clSyms[i];
    w.writeBits(revBits(clCode[s], clLen[s]), clLen[s]);
    if (clExtraBits[s] > 0) w.writeBits(clExtra[i], clExtraBits[s]);
  }
  for (const op of ops) {
    if (op.lit >= 0) {
      w.writeBits(revBits(litCode[op.lit], litLen[op.lit]), litLen[op.lit]);
    } else {
      const ls = lenSymbol(op.len);
      w.writeBits(revBits(litCode[ls], litLen[ls]), litLen[ls]);
      const li = ls - 257;
      if (LEN_EXTRA[li] > 0) w.writeBits(op.len - LEN_BASE[li], LEN_EXTRA[li]);
      const ds = distSymbol(op.dist);
      w.writeBits(revBits(distCode[ds], distLen[ds]), distLen[ds]);
      if (DIST_EXTRA[ds] > 0) w.writeBits(op.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeBits(revBits(litCode[256], litLen[256]), litLen[256]);
}

// A full zlib stream with the custom DEFLATE, or null when it is not smaller
// than the zlib level-9 stream of the same data.
function customZlib(raw: Uint8Array, rowLen: number): Uint8Array | null {
  const est = raw.length + 1024;
  const w = new BitWriter(est);
  w.writeBits(0x78, 8);
  w.writeBits(0xda, 8);
  // Note: header bytes must be written byte-aligned; BitWriter starts aligned.
  let at = 0;
  while (at < raw.length) {
    const end = Math.min(raw.length, at + BLOCK_SIZE);
    emitBlock(w, raw, at, end, end === raw.length, rowLen);
    at = end;
  }
  if (raw.length === 0) emitBlock(w, raw, 0, 0, true, rowLen);
  w.flush();
  const body = w.bytes();
  const out = new Uint8Array(body.length + 4);
  out.set(body, 0);
  const v = new DataView(out.buffer);
  v.setUint32(body.length, adler32(raw));
  return out;
}

// ---------- encode one image ----------
function encode(rgba: Uint8Array, width: number, height: number): Uint8Array {
  let best: { form: Form; data: Uint8Array; bytes: number; choice: Choice } | null = null;
  let spare: Uint8Array | null = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, data, bytes, choice };
      } else spare = data;
    }
  }
  if (best === null) throw new Error('no form');
  const { form, data } = best;
  // Final: zlib level 9 (default and filtered strategies) vs the custom
  // optimal-parse DEFLATE; keep the smallest stream.
  let idat: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (idat === null || z.length < idat.length) idat = new Uint8Array(z.buffer, z.byteOffset, z.length);
  }
  const custom = customZlib(data, width * form.bpp + 1);
  if (custom !== null && custom.length < (idat as Uint8Array).length) idat = custom;
  return pngOfForm(width, height, form, idat as Uint8Array);
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encode(image.rgba, image.width, image.height));
}
