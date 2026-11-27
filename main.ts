const { readFileSync, readdirSync, mkdirSync, writeFileSync } = require('node:fs');
const { join } = require('node:path');
const { crc32, deflateSync, inflateSync, constants } = require('node:zlib');

const signature = Buffer.from('89504e470d0a1a0a', 'hex');

function decodeInput(png) {
  if (!png.subarray(0, 8).equals(signature) ||
      png.toString('ascii', 12, 16) !== 'IHDR' ||
      png[24] !== 8 || png[25] !== 6 || png[28] !== 0) {
    throw new Error('Expected an 8-bit non-interlaced RGBA PNG');
  }
  const width = png.readUInt32BE(16);
  const height = png.readUInt32BE(20);
  const parts = [];
  for (let offset = 8; offset < png.length;) {
    const size = png.readUInt32BE(offset);
    const type = png.toString('ascii', offset + 4, offset + 8);
    if (type === 'IDAT') parts.push(png.subarray(offset + 8, offset + 8 + size));
    if (type === 'IEND') break;
    offset += size + 12;
  }
  const stride = width * 4;
  const raw = inflateSync(Buffer.concat(parts), { maxOutputLength: (stride + 1) * height });
  if (raw.length !== (stride + 1) * height) throw new Error('Unexpected scanline length');
  const rgba = Buffer.allocUnsafe(stride * height);
  for (let y = 0; y < height; y++) {
    const start = y * (stride + 1);
    if (raw[start] !== 0) throw new Error('Expected unfiltered input scanlines');
    raw.copy(rgba, y * stride, start + 1, start + stride + 1);
  }
  return { width, height, rgba };
}

function formsOf(rgba) {
  let opaque = true;
  let grey = true;
  let key = -1;
  let keyed = true;
  const words = new Uint32Array(rgba.buffer, rgba.byteOffset, rgba.length / 4);
  let counts = new Map();
  for (let i = 0, p = 0; i < words.length; i++, p += 4) {
    const r = rgba[p], g = rgba[p + 1], b = rgba[p + 2], a = rgba[p + 3];
    if (r !== g || r !== b) grey = false;
    if (a !== 255) {
      opaque = false;
      const rgb = (r << 16) | (g << 8) | b;
      if (a !== 0 || (key !== -1 && rgb !== key)) keyed = false;
      key = rgb;
    }
    if (counts) {
      const word = words[i];
      const entry = counts.get(word);
      if (entry) entry.count++;
      else if (counts.size === 256) counts = null;
      else counts.set(word, { word, r, g, b, a, count: 1 });
    }
  }
  keyed &&= !opaque;
  if (keyed) {
    for (let p = 0; p < rgba.length; p += 4) {
      if (rgba[p + 3] === 255 &&
          ((rgba[p] << 16) | (rgba[p + 1] << 8) | rgba[p + 2]) === key) {
        keyed = false;
        break;
      }
    }
  }

  const forms = [];
  if (counts) {
    const entries = [...counts.values()];
    const byCount = (x, y) => y.count - x.count;
    const luma = c => 299 * c.r + 587 * c.g + 114 * c.b;
    const alphaFirst = (x, y) => Number(x.a === 255) - Number(y.a === 255);
    const sorts = [byCount, (x, y) => alphaFirst(x, y) || x.a - y.a || luma(x) - luma(y)];
    if (!opaque) sorts.push((x, y) => alphaFirst(x, y) || byCount(x, y));
    for (const sort of sorts) {
      const sorted = entries.slice().sort(sort);
      const plte = Buffer.alloc(sorted.length * 3);
      const alpha = Buffer.alloc(sorted.length);
      const index = new Map();
      let alphaLength = 0;
      sorted.forEach(({ word, r, g, b, a }, i) => {
        index.set(word, i);
        plte[i * 3] = r;
        plte[i * 3 + 1] = g;
        plte[i * 3 + 2] = b;
        alpha[i] = a;
        if (a !== 255) alphaLength = i + 1;
      });
      const samples = Buffer.allocUnsafe(words.length);
      for (let i = 0; i < words.length; i++) samples[i] = index.get(words[i]);
      forms.push({ type: 3, bpp: 1, samples, plte, trns: alphaLength ? alpha.subarray(0, alphaLength) : null });
    }
  }

  function add(type, channels, trns = null) {
    const bpp = channels.length;
    const samples = bpp === 4 ? rgba : Buffer.allocUnsafe(words.length * bpp);
    if (bpp !== 4) {
      for (let p = 0, q = 0; p < rgba.length; p += 4) {
        for (let c = 0; c < bpp; c++) samples[q++] = rgba[p + channels[c]];
      }
    }
    forms.push({ type, bpp, samples, trns });
  }
  if (grey && (opaque || keyed)) add(0, [0], keyed ? Buffer.of(0, key & 255) : null);
  if (grey) add(4, [0, 3]);
  if (opaque || keyed) add(2, [0, 1, 2], keyed ? Buffer.of(0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255) : null);
  add(6, [0, 1, 2, 3]);
  return forms;
}

function filterRows({ bpp, samples }, width, height) {
  const stride = width * bpp;
  const pitch = stride + 1;
  const fixed = Array.from({ length: 5 }, () => Buffer.allocUnsafe(pitch * height));
  const minsum = Buffer.allocUnsafe(pitch * height);
  const pairs = Buffer.allocUnsafe(pitch * height);
  const seen = new Int32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const source = y * stride;
    const start = y * pitch;
    for (let t = 0; t < 5; t++) fixed[t][start] = t;
    for (let x = 0; x < stride; x++) {
      const i = source + x;
      const value = samples[i];
      const left = x >= bpp ? samples[i - bpp] : 0;
      const above = y ? samples[i - stride] : 0;
      const corner = y && x >= bpp ? samples[i - stride - bpp] : 0;
      const dl = Math.abs(above - corner);
      const da = Math.abs(left - corner);
      const dc = Math.abs(left + above - 2 * corner);
      const paeth = dl <= da && dl <= dc ? left : da <= dc ? above : corner;
      const q = start + 1 + x;
      fixed[0][q] = value;
      fixed[1][q] = value - left;
      fixed[2][q] = value - above;
      fixed[3][q] = value - ((left + above) >> 1);
      fixed[4][q] = value - paeth;
    }
    let bestSum = Infinity, bestPairs = Infinity;
    for (const row of fixed) {
      stamp++;
      let sum = 0, distinct = 0, previous = row[start + 1];
      for (let i = start + 1; i < start + pitch; i++) {
        const byte = row[i];
        sum += byte < 128 ? byte : 256 - byte;
        const pair = (previous << 8) | byte;
        if (i !== start + 1 && seen[pair] !== stamp) {
          seen[pair] = stamp;
          distinct++;
        }
        previous = byte;
      }
      if (sum < bestSum) {
        bestSum = sum;
        row.copy(minsum, start, start, start + pitch);
      }
      if (distinct < bestPairs) {
        bestPairs = distinct;
        row.copy(pairs, start, start, start + pitch);
      }
    }
  }
  return [...fixed, minsum, pairs];
}

function chunk(type, data) {
  const result = Buffer.allocUnsafe(data.length + 12);
  result.writeUInt32BE(data.length);
  result.write(type, 4, 4, 'ascii');
  data.copy(result, 8);
  result.writeUInt32BE(crc32(result.subarray(4, -4)), result.length - 4);
  return result;
}

// RFC 1951 length and distance alphabets.
const lengthBase = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const lengthExtra = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const distanceBase = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const distanceExtra = distanceBase.map((_, i) => Math.max(0, (i >> 1) - 1));
const codeLengthOrder = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
const lengthCode = new Uint8Array(259);
const distanceCode = new Uint8Array(32769);
for (let i = 0; i < lengthBase.length; i++) lengthCode.fill(i, lengthBase[i], lengthBase[i+1]);
for (let i = 0; i < distanceBase.length; i++) distanceCode.fill(i, distanceBase[i], distanceBase[i+1]);

function huffman(frequencies, maxBits) {
  const active = [];
  frequencies.forEach((count, i) => { if (count) active.push(i); });
  const bits = new Uint8Array(frequencies.length);
  if (active.length <= 1) {
    bits[active[0] ?? 0] = 1;
    return bits;
  }
  // Raise the weight floor only when an unconstrained tree exceeds the format limit.
  for (let floor = 1;; floor *= 2) {
    const queue = active.map(i => ({ i, weight: Math.max(floor, frequencies[i]) }));
    queue.sort((a, b) => b.weight - a.weight || b.i - a.i);
    while (queue.length > 1) {
      const left = queue.pop();
      const right = queue.pop();
      const weight = left.weight + right.weight;
      let at = queue.length;
      while (at && queue[at - 1].weight < weight) at--;
      queue.splice(at, 0, { weight, left, right });
    }
    let longest = 0;
    function visit(node, depth) {
      if (node.left) {
        visit(node.left, depth + 1);
        visit(node.right, depth + 1);
      } else {
        bits[node.i] = depth;
        longest = Math.max(longest, depth);
      }
    }
    visit(queue[0], 0);
    if (longest <= maxBits) return bits;
  }
}

function codebook(bits) {
  const counts = new Int32Array(16);
  const next = new Int32Array(16);
  for (const n of bits) if (n) counts[n]++;
  for (let n = 1; n < 16; n++) next[n] = (next[n-1] + counts[n-1]) << 1;
  return Uint16Array.from(bits, n => {
    let word = n ? next[n]++ : 0;
    let reverse = 0;
    for (let i = 0; i < n; i++, word >>>= 1) reverse = (reverse << 1) | (word & 1);
    return reverse;
  });
}

function writeDeflate(raw, tokens, blockSize) {
  const boundaries = typeof blockSize === 'number' ? [] : blockSize;
  if (typeof blockSize === 'number') {
    for (let end = blockSize; end < tokens.length; end += blockSize) boundaries.push(end);
    boundaries.push(tokens.length);
  }
  const output = [0x78, 0xda];
  let pending = 0, used = 0;
  function put(word, bits) {
    pending |= word << used;
    used += bits;
    while (used >= 8) {
      output.push(pending & 255);
      pending >>>= 8;
      used -= 8;
    }
  }
  let start = 0;
  for (const end of boundaries) {
    const lit = new Uint32Array(286);
    const dist = new Uint32Array(30);
    lit[256] = 1;
    for (let i = start; i < end; i++) {
      const token = tokens[i];
      if (token < 256) lit[token]++;
      else {
        lit[257 + lengthCode[token >>> 16]]++;
        dist[distanceCode[token & 65535]]++;
      }
    }
    const lb = huffman(lit, 15);
    const db = huffman(dist, 15);
    let nl = lb.length, nd = db.length;
    while (!lb[nl - 1]) nl--;
    while (!db[nd - 1]) nd--;
    const lengths = [...lb.subarray(0, nl), ...db.subarray(0, nd)];
    const runs = [];
    const cf = new Uint32Array(19);
    function add(symbol, extra = 0, bits = 0) {
      cf[symbol]++;
      runs.push([symbol, extra, bits]);
    }
    for (let i = 0; i < lengths.length;) {
      const n = lengths[i];
      let count = 1;
      while (lengths[i + count] === n) count++;
      i += count;
      if (!n) {
        while (count >= 11) {
          const take = Math.min(138, count);
          add(18, take - 11, 7);
          count -= take;
        }
        if (count >= 3) {
          add(17, count - 3, 3);
          count = 0;
        }
      } else {
        add(n);
        count--;
        while (count >= 3) {
          const take = Math.min(6, count);
          add(16, take - 3, 2);
          count -= take;
        }
      }
      while (count-- > 0) add(n);
    }
    const cb = huffman(cf, 7);
    const cc = codebook(cb);
    let nc = codeLengthOrder.length;
    while (nc > 4 && !cb[codeLengthOrder[nc - 1]]) nc--;
    put(end === tokens.length ? 5 : 4, 3); // BFINAL followed by dynamic BTYPE.
    put(nl - 257, 5);
    put(nd - 1, 5);
    put(nc - 4, 4);
    for (let i = 0; i < nc; i++) put(cb[codeLengthOrder[i]], 3);
    for (const [symbol, extra, bits] of runs) {
      put(cc[symbol], cb[symbol]);
      put(extra, bits);
    }
    const lc = codebook(lb), dc = codebook(db);
    for (let i = start; i < end; i++) {
      const token = tokens[i];
      if (token < 256) put(lc[token], lb[token]);
      else {
        const length = token >>> 16, distance = token & 65535;
        const l = lengthCode[length], d = distanceCode[distance];
        put(lc[l + 257], lb[l + 257]);
        put(length - lengthBase[l], lengthExtra[l]);
        put(dc[d], db[d]);
        put(distance - distanceBase[d], distanceExtra[d]);
      }
    }
    put(lc[256], lb[256]);
    start = end;
  }
  if (used) output.push(pending);
  let a = 1, b = 0;
  for (let start = 0; start < raw.length; start += 4096) {
    const end = Math.min(raw.length, start + 4096);
    for (let i = start; i < end; i++) {
      a += raw[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  output.push(b >>> 8, b & 255, a >>> 8, a & 255);
  return Buffer.from(output);
}

// Recover zlib's parse to seed the cost model and offer its matches to the parser.
function readDeflate(stream, n, trackMatches = true) {
  let offset = 2;
  let pending = 0, used = 0;
  function peek(bits) {
    while (used < bits) {
      pending |= stream[offset++] << used;
      used += 8;
    }
    return pending & ((1 << bits) - 1);
  }
  function take(bits) {
    const result = peek(bits);
    pending >>>= bits;
    used -= bits;
    return result;
  }
  function table(bits) {
    const longest = Math.max(...bits);
    const codes = codebook(bits);
    const values = new Uint16Array(1 << longest);
    bits.forEach((size, symbol) => {
      if (!size) return;
      for (let i = codes[symbol]; i < values.length; i += 1 << size) values[i] = (symbol << 4) | size;
    });
    return { longest, values };
  }
  function read({ longest, values }) {
    const packed = values[peek(longest)];
    if (!packed) throw new Error('Invalid DEFLATE symbol');
    take(packed & 15);
    return packed >>> 4;
  }

  const matches = trackMatches ? new Int32Array(n) : null;
  const tokens = [];
  let position = 0;
  let last;
  do {
    last = take(1);
    const type = take(2);
    if (type === 0) {
      take(used % 8);
      const length = take(16);
      take(16);
      for (let i = 0; i < length; i++) tokens.push(take(8));
      position += length;
      continue;
    }
    let lb, db;
    if (type === 1) {
      lb = Uint8Array.from({ length: 288 }, (_, i) => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8);
      db = new Uint8Array(32).fill(5);
    } else {
      const nl = take(5) + 257, nd = take(5) + 1, nc = take(4) + 4;
      const cb = new Uint8Array(19);
      for (let i = 0; i < nc; i++) cb[codeLengthOrder[i]] = take(3);
      const ct = table(cb);
      const lengths = [];
      while (lengths.length < nl + nd) {
        const symbol = read(ct);
        if (symbol < 16) lengths.push(symbol);
        else {
          const count = symbol === 16 ? take(2) + 3 : symbol === 17 ? take(3) + 3 : take(7) + 11;
          const value = symbol === 16 ? lengths[lengths.length - 1] : 0;
          for (let i = 0; i < count; i++) lengths.push(value);
        }
      }
      lb = lengths.slice(0, nl);
      db = lengths.slice(nl);
    }
    const lt = table(lb), dt = table(db);
    for (;;) {
      const symbol = read(lt);
      if (symbol === 256) break;
      if (symbol < 256) {
        tokens.push(symbol);
        position++;
      } else {
        const l = symbol - 257;
        const length = lengthBase[l] + take(lengthExtra[l]);
        const d = read(dt);
        const distance = distanceBase[d] + take(distanceExtra[d]);
        tokens.push((length << 16) | distance);
        if (matches) for (let i = 0; i < length - 2; i++) matches[position + i] = ((length - i) << 16) | distance;
        position += length;
      }
    }
  } while (!last);
  if (position !== n) throw new Error('Unexpected DEFLATE output length');
  return { matches, tokens };
}

// Estimate the cost of merging adjacent token groups. The encoder still measures
// the resulting stream, including the real Huffman headers, before using it.
function splitBlocks(tokens, step, headerCost) {
  const alphabet = 316;
  const groups = Math.ceil(tokens.length / step);
  const hist = Array.from({ length: groups }, () => new Uint32Array(alphabet));
  for (let i = 0; i < tokens.length; i++) {
    const group = hist[(i / step) | 0];
    const token = tokens[i];
    if (token < 256) group[token]++;
    else {
      group[257 + lengthCode[token >>> 16]]++;
      group[286 + distanceCode[token & 65535]]++;
    }
  }
  const xlogx = Float64Array.from({ length: 32 * step + 2 }, (_, i) => i > 1 ? i * Math.log2(i) : 0);
  const cost = new Float64Array(groups + 1).fill(Infinity);
  const choice = new Uint32Array(groups);
  const counts = new Uint32Array(alphabet);
  cost[groups] = 0;
  for (let start = groups - 1; start >= 0; start--) {
    counts.fill(0);
    let literalTotal = 0, distanceTotal = 0, entropy = 0;
    for (let end = start; end < Math.min(groups, start + 32); end++) {
      const group = hist[end];
      for (let i = 0; i < alphabet; i++) {
        const add = group[i];
        if (!add) continue;
        entropy += xlogx[counts[i] + add] - xlogx[counts[i]];
        counts[i] += add;
        if (i < 286) literalTotal += add;
        else distanceTotal += add;
      }
      const size = headerCost + xlogx[literalTotal] + xlogx[distanceTotal] - entropy + cost[end + 1];
      if (size < cost[start]) {
        cost[start] = size;
        choice[start] = end + 1;
      }
    }
  }
  const boundaries = [];
  for (let at = 0; at < groups;) {
    at = choice[at];
    boundaries.push(Math.min(tokens.length, at * step));
  }
  return boundaries;
}

// Approximate the lowest-cost LZ77 parse by walking the byte positions backwards.
function optimalDeflate(raw, pitch, bpp, candidates, seed) {
  const n = raw.length;
  const prev = new Int32Array(n);
  const longPrev = new Int32Array(n);
  const run = new Uint32Array(n);
  const hashes = new Int32Array(1 << 17).fill(-1);
  const longHashes = new Int32Array(1 << 17).fill(-1);
  const view = new DataView(raw.buffer, raw.byteOffset, n);
  for (let i = n - 2; i >= 0; i--) {
    if (raw[i] === raw[i+1]) run[i] = run[i+1] + 1;
  }
  for (let i = 0; i < n - 2; i++) {
    const word = (raw[i] << 16) | (raw[i+1] << 8) | raw[i+2];
    let hash = Math.imul(word, 0x9e3779b1) >>> 15;
    // Keep positions near the end of a byte run in separate chains.
    if (run[i] >= 2) hash = (hash + Math.imul(Math.min(run[i], 258), 257)) & 131071;
    prev[i] = hashes[hash];
    hashes[hash] = i;
    if (i + 5 < n) {
      const tail = (raw[i+3] << 16) | (raw[i+4] << 8) | raw[i+5];
      const wide = (hash ^ (Math.imul(tail, 0xd1b54a35) >>> 15)) & 131071;
      longPrev[i] = longHashes[wide];
      longHashes[wide] = i;
    } else longPrev[i] = -1;
  }

  const distances = [1, bpp, pitch, 2 * pitch, 3 * pitch];
  const nearby = distances.map(distance => {
    const matches = new Uint16Array(n);
    for (let i = n - 1, length = 0; i >= distance; i--) {
      length = raw[i] === raw[i - distance] ? Math.min(258, length + 1) : 0;
      matches[i] = length;
    }
    return matches;
  });
  const cost = new Float32Array(n + 1);
  const choice = new Int32Array(n);
  const literalCost = new Float32Array(286).fill(8);
  const distCost = new Float32Array(30).fill(5);
  const lengthCost = new Float32Array(259);
  const lengthEnds = lengthBase.map((_, i) => (lengthBase[i+1] ?? 259) - 1);
  const seedParse = readDeflate(seed, n);
  const lf = new Uint32Array(286), df = new Uint32Array(30);
  let matches = 0;
  for (const token of seedParse.tokens) {
    if (token < 256) lf[token]++;
    else {
      lf[257 + lengthCode[token >>> 16]]++;
      df[distanceCode[token & 65535]]++;
      matches++;
    }
  }
  for (let i = 0; i < lf.length; i++) literalCost[i] = Math.log2((seedParse.tokens.length + 286) / (lf[i] + 1));
  for (let i = 0; i < df.length; i++) distCost[i] = Math.log2((matches + 30) / (df[i] + 1));
  const regionShift = 18;
  const regionSize = 1 << regionShift;
  const regionCount = Math.ceil(n / regionSize);
  const local = Array.from({ length: regionCount }, () => ({
    lit: new Uint32Array(286), dist: new Uint32Array(30), count: 0, matches: 0,
  }));
  let position = 0;
  for (const token of seedParse.tokens) {
    const region = local[position >>> regionShift];
    region.count++;
    if (token < 256) {
      region.lit[token]++;
      position++;
    } else {
      region.lit[257 + lengthCode[token >>> 16]]++;
      region.dist[distanceCode[token & 65535]]++;
      region.matches++;
      position += token >>> 16;
    }
  }
  const regionalLit = new Float32Array(286);
  const regionalDist = new Float32Array(30);
  for (let i = n - 1; i >= 0; i--) {
    if (i === n - 1 || (i & (regionSize - 1)) === regionSize - 1) {
      const region = local[i >>> regionShift];
      const weight = 0.80;
      for (let c = 0; c < regionalLit.length; c++) {
        const p = (region.lit[c] + 1) / (region.count + 286);
        regionalLit[c] = -Math.log2(weight * p + (1 - weight) * 2 ** -literalCost[c]);
      }
      for (let c = 0; c < regionalDist.length; c++) {
        const p = (region.dist[c] + 1) / (region.matches + 30);
        regionalDist[c] = -Math.log2(weight * p + (1 - weight) * 2 ** -distCost[c]);
      }
      for (let len = 3; len <= 258; len++) lengthCost[len] = regionalLit[257 + lengthCode[len]] + lengthExtra[lengthCode[len]];
    }
    let best = regionalLit[raw[i]] + cost[i+1];
    let selected = raw[i];
    const limit = Math.min(258, n - i);
    if (run[i] >= 257 && i && raw[i] === raw[i-1]) {
      const dc = regionalDist[0];
      const remainder = (run[i] + 1) % 258;
      for (let trial = 0; trial < 3; trial++) {
        const len = trial < 2 ? 258 - trial : remainder;
        if (len < 3) break;
        const total = lengthCost[len] + dc + cost[i+len];
        if (total < best) {
          best = total;
          selected = (len << 16) | 1;
        }
      }
      cost[i] = best;
      choice[i] = selected;
      continue;
    }
    let longest = 2;
    let cheapestDistance = Infinity;
    const seeded = seedParse.matches[i];
    const seededLength = seeded >>> 16;
    const seededDistance = seeded & 65535;
    let old = i - 1;
    // Try nearby repetitions and same-column matches before the general hash chain.
    const probes = seededLength >= 224 ? 0 : candidates;
    for (let probe = -6; probe < probes; probe++) {
      if (probe === -6) old = seededLength >= 3 ? i - seededDistance : -1;
      else if (probe < 0) old = i - distances[probe + 5];
      if (probe === 0) old = prev[i];
      if (probe === 2) old = longPrev[i];
      if (probe >= 0 && (old < 0 || i - old > 32768)) {
        if (probe < 2) {
          probe = 1;
          continue;
        }
        break;
      }
      if (old >= 0 && i - old <= 32768 && limit >= 3) {
        const distance = i - old;
        const ds = distanceCode[distance];
        const dc = regionalDist[ds] + distanceExtra[ds];
        if ((dc < cheapestDistance || longest < limit) &&
            raw[i] === raw[old] && raw[i+1] === raw[old+1] && raw[i+2] === raw[old+2]) {
          let len = probe === -6 ? seededLength : probe < 0 ? nearby[probe + 5][i] : Math.max(3, Math.min(limit, run[i] + 1, run[old] + 1));
          if (dc < cheapestDistance || len >= longest || raw[i + longest] === raw[old + longest]) {
            while (probe >= 0 && len + 4 <= limit && view.getUint32(i + len) === view.getUint32(old + len)) len += 4;
            while (probe >= 0 && len < limit && raw[i + len] === raw[old + len]) len++;
            if (len > longest || dc < cheapestDistance) {
              const minimum = dc < cheapestDistance ? 3 : longest + 1;
              if (dc < cheapestDistance) cheapestDistance = dc;
              if (len > longest) longest = len;
              // Evaluate code boundaries, plus lengths adjacent to the longest match.
              for (let l = len; l >= minimum;) {
                const total = lengthCost[l] + dc + cost[i+l];
                if (total < best) {
                  best = total;
                  selected = (l << 16) | distance;
                }
                if (l > len - 2) l--;
                else {
                  const code = lengthCode[l] - 1;
                  l = code >= 0 ? lengthEnds[code] : 2;
                }
              }
            }
          }
        }
      }
      if (longest === limit && (probe === -5 || probe === -4 || cheapestDistance <= 3)) break;
      if (probe >= 0) old = probe < 2 ? prev[old] : longPrev[old];
    }
    cost[i] = best;
    choice[i] = selected;
  }
  const tokens = [];
  for (let i = 0; i < n;) {
    const token = choice[i];
    tokens.push(token);
    i += token < 256 ? 1 : token >>> 16;
  }
  let best = writeDeflate(raw, tokens, tokens.length);
  const seeded = writeDeflate(raw, seedParse.tokens, 2048);
  if (seeded.length < best.length) best = seeded;
  for (const blockSize of [2048, 8192, splitBlocks(tokens, 512, 400), splitBlocks(tokens, 256, 220)]) {
    const stream = writeDeflate(raw, tokens, blockSize);
    if (stream.length < best.length) best = stream;
  }
  return best;
}

function contextualRows(rows, height, group, level, count) {
  const pitch = rows[0].length / height;
  const raw = Buffer.allocUnsafe(rows[0].length);
  for (let start = 0; start < raw.length; start += group * pitch) {
    const end = Math.min(raw.length, start + group * pitch);
    // The Up residual is all zero on a duplicate scanline. Keep it when
    // it also repeats the preceding scanline's filter and residual.
    if (group === 1 && start && raw[start - pitch] === 2 &&
        rows[2].subarray(start, end).equals(rows[2].subarray(start - pitch, start)) &&
        rows[0].subarray(start + 1, end).equals(rows[0].subarray(start - pitch + 1, start))) {
      rows[2].copy(raw, start, start, end);
      continue;
    }
    const dictionary = raw.subarray(Math.max(0, start - 4 * pitch), start);
    let winner, size = Infinity;
    for (let i = 0; i < count; i++) {
      const row = rows[i].subarray(start, end);
      const length = deflateSync(row, { level, memLevel: 5, chunkSize: 4096, dictionary }).length;
      if (length < size) {
        size = length;
        winner = row;
      }
    }
    winner.copy(raw, start);
  }
  return raw;
}

function encode({ width, height, rgba }) {
  let best = null;
  let bestSize = Infinity;
  let first = null;
  for (const form of formsOf(rgba)) {
    const extras = [];
    if (form.plte) extras.push(chunk('PLTE', form.plte));
    if (form.trns) extras.push(chunk('tRNS', form.trns));
    const overhead = 57 + extras.reduce((sum, part) => sum + part.length, 0);
    const rows = filterRows(form, width, height);
    function consider(idat) {
      const size = overhead + idat.length;
      if (size < bestSize) {
        bestSize = size;
        best = { form, extras, idat };
      }
      return size;
    }
    function trial(raw, level, memLevel, strategy, windowBits = 15, limit = Infinity) {
      if (limit < 1) return Infinity;
      const options = { level, memLevel, strategy, windowBits };
      if (Number.isFinite(limit)) options.maxOutputLength = limit;
      try {
        return consider(deflateSync(raw, options));
      } catch (error) {
        if (error.code === 'ERR_BUFFER_TOO_LARGE') return Infinity;
        throw error;
      }
    }
    for (const raw of rows) {
      const limit = first ? first.size - overhead - 1 : Infinity;
      const size = trial(raw, 3, 8, constants.Z_DEFAULT_STRATEGY, 15, limit);
      if (!first || size < first.size) first = { raw, size, trial, rows, consider, overhead, bpp: form.bpp };
      // An unfinished stream that already exceeds the winner cannot improve it.
      trial(raw, 9, 8, constants.Z_RLE, 15, bestSize - overhead - 1);
    }
  }
  const contenders = [{ raw: first.raw, size: first.trial(first.raw, 6, 8, constants.Z_DEFAULT_STRATEGY) }];
  let { raw } = first;
  for (const [group, level, count] of [[1, 1, 5], [4, 2, 7], [16, 3, 7]]) {
    const contextual = contextualRows(first.rows, height, group, level, count);
    const contextSize = first.trial(contextual, 6, 8, constants.Z_DEFAULT_STRATEGY);
    contenders.push({ raw: contextual, size: contextSize });
  }
  contenders.sort((a, b) => a.size - b.size);
  let smallest = Infinity, seed;
  for (const candidate of contenders.slice(0, 2)) {
    const stream = deflateSync(candidate.raw, { level: 7, memLevel: 9 });
    const { tokens } = readDeflate(stream, candidate.raw.length, false);
    const repacked = writeDeflate(candidate.raw, tokens, splitBlocks(tokens, 256, 295));
    const bytes = Math.min(first.consider(stream), first.consider(repacked));
    if (bytes < smallest) {
      smallest = bytes;
      raw = candidate.raw;
      seed = stream;
    }
  }
  first.consider(optimalDeflate(raw, raw.length / height, first.bpp, 6, seed));
  for (const [memLevel, strategy, windowBits] of [
    [9, constants.Z_DEFAULT_STRATEGY, 15], [8, constants.Z_FILTERED, 10],
  ]) first.trial(raw, 9, memLevel, strategy, windowBits, bestSize - first.overhead - 1);
  const header = Buffer.alloc(13);
  header.writeUInt32BE(width);
  header.writeUInt32BE(height, 4);
  header[8] = 8;
  header[9] = best.form.type;
  return Buffer.concat([
    signature, chunk('IHDR', header), ...best.extras,
    chunk('IDAT', best.idat), chunk('IEND', Buffer.alloc(0)),
  ]);
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(input, { withFileTypes: true })
  .filter(entry => entry.isDirectory()).map(entry => entry.name).sort()) {
  const png = encode(decodeInput(readFileSync(join(input, id, 'image.png'))));
  const destination = join(output, id);
  mkdirSync(destination, { recursive: true });
  writeFileSync(join(destination, 'image.png'), png);
}
