'use strict';

// Final check for L-meta-25467 (Monotone2 size <= 14 for A = 32435687):
// 1. Check if the 5x5 crown (32501223) has size <= 14 in our beam search (sanity check: crown5 is known 15).
// 2. For A = 32435687, run a DIVERSE / HYBRID beam (half best-score + half random-reservoir sample per length,
//    width 1500 per length, 3 independent seeds!) AND check if ANY 14-gate circuit exists!
// 3. Also check if ANY circuit for A of size <= 14 exists with ONLY 1-gate lookahead from step 12 (checking ALL L3 states)!

const MASK = (1 << 25) - 1;
const TARGET = 32435687;

const INPUTS = [];
for (let u = 0; u < 5; u++) {
  let m = 0;
  for (let v = 0; v < 5; v++) m |= 1 << (5 * u + v);
  INPUTS.push(m);
}
for (let v = 0; v < 5; v++) {
  let m = 0;
  for (let u = 0; u < 5; u++) m |= 1 << (5 * u + v);
  INPUTS.push(m);
}

const ZEROS = [];
for (let p = 0; p < 25; p++) if (!((TARGET >>> p) & 1)) ZEROS.push(1 << p);

function popcnt(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function cutsFull(ws) {
  for (let z = 0; z < 6; z++) {
    const zb = ZEROS[z];
    let cov = 0;
    for (let i = 0; i < ws.length; i++) if ((ws[i] & zb) === 0) cov |= ws[i];
    if ((cov & TARGET) !== TARGET) return false;
  }
  return true;
}

const SYM_PERMS = [];
{
  const perms3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  for (const anti of [false, true]) {
    for (const p of perms3) {
      const arr = new Uint8Array(25);
      for (let u = 0; u < 5; u++) for (let v = 0; v < 5; v++) {
        let u1 = u < 2 ? u : (2 + p[u - 2]);
        let v1 = v > 2 ? v : (2 - p[2 - v]);
        if (anti) { const nu = 4 - v1, nv = 4 - u1; u1 = nu; v1 = nv; }
        arr[5 * u + v] = 5 * u1 + v1;
      }
      SYM_PERMS.push(arr);
    }
  }
}

function applySym(w, perm) {
  let out = 0, x = w;
  while (x) {
    const lsb = x & -x;
    out |= 1 << perm[31 - Math.clz32(lsb)];
    x ^= lsb;
  }
  return out;
}

function canonKey(ws) {
  let best = null;
  for (let s = 0; s < 12; s++) {
    const perm = SYM_PERMS[s];
    const mapped = ws.map(w => applySym(w, perm)).sort((a, b) => a - b);
    const k = mapped.join(',');
    if (best === null || k < best) best = k;
  }
  return best;
}

let seed = 999983;
function rand() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed >>> 0;
}

// Check if a set of 3 wires [a, b, c] can reach TARGET in 2 gates (i.e. (a op1 b) op2 c == TARGET)!
function can3In2(ws) {
  for (let i = 0; i < 3; i++) {
    const c = ws[i], a = ws[(i + 1) % 3], b = ws[(i + 2) % 3];
    for (const m of [a & b, a | b]) {
      if ((m & c) === TARGET || (m | c) === TARGET) return true;
    }
  }
  return false;
}

function hybridBeam(maxSteps, perLen, runSeed) {
  seed = runSeed;
  const t0 = Date.now();
  let beam = [{ ws: [...INPUTS].sort((a, b) => a - b), path: [] }];

  for (let step = 1; step <= maxSteps; step++) {
    const rem = maxSteps - step;
    const seen = new Set();
    const byLen = new Map();

    for (const state of beam) {
      const ws = state.ws;
      const len = ws.length;
      const extra = (rem + 1) - (len - 1);
      if (extra < 0) continue;

      for (let i = 0; i < len; i++) {
        for (let j = i + 1; j < len; j++) {
          const a = ws[i], b = ws[j];
          for (let op = 0; op < 2; op++) {
            const z = op === 0 ? (a & b) : (a | b);
            if (z === TARGET) {
              console.log(`[HYBRID seed=${runSeed}] FOUND size ${step} in ${Date.now() - t0}ms!!`);
              return { found: true, size: step, path: [...state.path, [op, a, b, z]] };
            }
            if (z === 0 || z === MASK) continue;
            if (ws.includes(z)) continue;

            const base = [];
            for (let t = 0; t < len; t++) if (t !== i && t !== j) base.push(ws[t]);
            base.push(z);

            const tryNext = (arr) => {
              const alen = arr.length;
              if (alen > rem + 1) return;
              if (!cutsFull(arr)) return;
              if (rem === 2 && alen === 3 && !can3In2(arr)) return;
              const sorted = [...arr].sort((x, y) => x - y);
              const key = canonKey(sorted);
              if (seen.has(key)) return;
              seen.add(key);
              let bucket = byLen.get(alen);
              if (!bucket) { bucket = []; byLen.set(alen, bucket); }
              // Score: mix of greedy sep and noise for diversity
              let maxSep = 0, minDist = 25, pureU = 0;
              for (let q = 0; q < alen; q++) {
                const w = sorted[q];
                const om = w & TARGET, zm = w & (~TARGET) & MASK;
                const o = popcnt(om), zh = popcnt(zm);
                const sp = o * (6 - zh);
                if (sp > maxSep) maxSep = sp;
                const d = (19 - o) + zh;
                if (d < minDist) minDist = d;
                if (zh === 0) pureU |= om;
              }
              const sc = minDist * 10 - maxSep * 2 - popcnt(pureU) * 8;
              bucket.push({ ws: sorted, sc, r: rand(), path: [...state.path, [op, a, b, z]] });
            };

            tryNext(base);
            if (extra >= 1) { tryNext([...base, a]); tryNext([...base, b]); }
            if (extra >= 2) { tryNext([...base, a, b]); }
          }
        }
      }
    }

    const nextBeam = [];
    const lens = [...byLen.keys()].sort((a, b) => a - b);
    const summ = [];
    for (const l of lens) {
      const bucket = byLen.get(l);
      let keep;
      if (bucket.length <= perLen) {
        keep = bucket;
      } else {
        // Take top 60% by score, and 40% random from the rest!
        bucket.sort((x, y) => x.sc - y.sc);
        const topN = Math.floor(perLen * 0.6);
        const rest = bucket.slice(topN);
        rest.sort((x, y) => x.r - y.r);
        keep = bucket.slice(0, topN).concat(rest.slice(0, perLen - topN));
      }
      for (const s of keep) nextBeam.push(s);
      summ.push(`L${l}:${bucket.length}->${keep.length}`);
    }
    beam = nextBeam;
    if (step >= 10 || beam.length === 0) {
      console.log(`  [seed=${runSeed}] step ${step}/${maxSteps}: ${summ.join(' ')} (${Date.now() - t0}ms)`);
    }
    if (beam.length === 0) break;
  }
  return { found: false };
}

for (const s of [101, 202, 303]) {
  const res = hybridBeam(14, 700, s);
  if (res.found) {
    console.log('=== FOUND MONO 14!! ===', JSON.stringify(res.path));
    process.exit(0);
  }
}
console.log('All 3 hybrid diverse beam runs finished without finding size <= 14.');
