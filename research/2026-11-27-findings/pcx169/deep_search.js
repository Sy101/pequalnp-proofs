// Deep exploration of PHP(3,2), PHP(4,3), PHP(5,4) resolution refutations:
// 1. Inspect the 156-line proof of PHP(5,4)
// 2. Test multi-start SA + Macro-moves + Non-regular cuts + Rewire + RPI + LU on PHP(4,3) and PHP(5,4)
// 3. Test exact forward/backward search on PHP(3,2) for <= 9 res steps!
'use strict';

function makePHP(m, n) {
  const numVars = m * n;
  const axioms = [];
  for (let i = 0; i < m; i++) {
    let pos = 0;
    for (let j = 0; j < n; j++) pos |= (1 << (i * n + j));
    axioms.push([pos, 0]);
  }
  for (let j = 0; j < n; j++) {
    for (let i1 = 0; i1 < m; i1++) {
      for (let i2 = i1 + 1; i2 < m; i2++) {
        const neg = (1 << (i1 * n + j)) | (1 << (i2 * n + j));
        axioms.push([0, neg]);
      }
    }
  }
  return { m, n, numVars, axioms };
}

function maskKey(pos, neg) { return pos * 1048576 + neg; }
function popcount(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24;
}
function fmtClause(pos, neg, m, n) {
  const parts = [];
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++) {
      const v = i * n + j;
      if ((pos >> v) & 1) parts.push(`${i}${j}`);
      if ((neg >> v) & 1) parts.push(`-${i}${j}`);
    }
  return '{' + parts.join(',') + '}';
}

function resolveMask(a, b, v) {
  const bit = 1 << v;
  if ((a.pos & bit) && (b.neg & bit)) {
    return { pos: (a.pos & ~bit) | b.pos, neg: a.neg | (b.neg & ~bit), sw: false };
  }
  if ((b.pos & bit) && (a.neg & bit)) {
    return { pos: (b.pos & ~bit) | a.pos, neg: b.neg | (a.neg & ~bit), sw: true };
  }
  return null;
}

// =========================================================================
// PART 1: Forward / Random-Pool test on PHP(3, 2) - is 10 res steps optimal?
// Wait: for PHP(3,2) we have 9 axioms. Can ANY 9-step resolution DAG derive empty?
// Let's test via a fast backtracking / IDDFS on DAGs of size <= 9!
// Wait: every resolution step resolves two existing clauses on some variable v.
// At step 9 (last step), we must produce empty clause => two unit clauses {+v} and {-v}.
// Even better: run a fast randomized greedy/A* + bounded BFS on PHP(3,2)!
// =========================================================================
function testPHP32_9steps() {
  const php = makePHP(3, 2);
  // Compute ALL non-tautological clauses reachable from PHP(3,2) with their minimum single-clause derivation depth
  // Just to see how small the clause space of PHP(3,2) is!
  const map = new Map();
  const list = [];
  for (const [p, ng] of php.axioms) {
    const k = maskKey(p, ng);
    map.set(k, 0);
    list.push({ pos: p, neg: ng, d: 0 });
  }
  for (let round = 1; round <= 4; round++) {
    const len = list.length;
    for (let i = 0; i < len; i++) {
      for (let j = i + 1; j < len; j++) {
        const a = list[i], b = list[j];
        const pivs = (a.pos & b.neg) | (b.pos & a.neg);
        if (!pivs) continue;
        let m = pivs;
        while (m) {
          const bit = m & -m;
          m ^= bit;
          const v = 31 - Math.clz32(bit);
          const r = resolveMask(a, b, v);
          if (r.pos & r.neg) continue; // skip tautology
          const k = maskKey(r.pos, r.neg);
          if (!map.has(k)) {
            map.set(k, round);
            list.push({ pos: r.pos, neg: r.neg, d: round });
          }
        }
      }
    }
    console.log(`PHP(3,2) BFS round ${round}: ${list.length} non-taut clauses, empty=${map.has(0) ? map.get(0) : 'no'}`);
  }
}

testPHP32_9steps();

// =========================================================================
// PART 2: Build parameterized Buss-Turan with Q-sharing and test ALL variants on PHP(5,4)!
// Wait: what if we use Q_k(i, h) at MULTIPLE layers, OR what if we test ALL
// subsets of (layer, hole) using Q-sharing, AND ALSO test **Pigeon-Pair** and **Hole-Pair** tricks?!
// =========================================================================
function buildBussTuranWithQ(m, n, qConfig) {
  const php = makePHP(m, n);
  const nodes = [];
  const map = new Map();
  function addNode(pos, neg, p1, p2, v) {
    const k = maskKey(pos, neg);
    if (map.has(k)) return map.get(k);
    const id = nodes.length;
    nodes.push({ pos, neg, p1, p2, v });
    map.set(k, id);
    return id;
  }
  const pigAx = [];
  for (let i = 0; i < m; i++) {
    let pos = 0;
    for (let j = 0; j < n; j++) pos |= (1 << (i * n + j));
    pigAx.push(addNode(pos, 0, -1, -1, -1));
  }
  const holeAx = Array.from({ length: n }, () =>
    Array.from({ length: m }, () => new Int32Array(m).fill(-1))
  );
  for (let j = 0; j < n; j++) {
    for (let i1 = 0; i1 < m; i1++) {
      for (let i2 = i1 + 1; i2 < m; i2++) {
        const neg = (1 << (i1 * n + j)) | (1 << (i2 * n + j));
        const id = addNode(0, neg, -1, -1, -1);
        holeAx[j][i1][i2] = id;
        holeAx[j][i2][i1] = id;
      }
    }
  }
  function res(id1, id2, v) {
    const r = resolveMask(nodes[id1], nodes[id2], v);
    if (!r) throw new Error('Bad res');
    return r.sw ? addNode(r.pos, r.neg, id2, id1, v) : addNode(r.pos, r.neg, id1, id2, v);
  }
  const P = new Map();
  P.set(`1,${(1 << n) - 1}`, pigAx[0]);
  for (let k = 2; k <= m; k++) {
    const targetSize = n - k + 1;
    const pNew = k - 1;
    // Precompute Q if requested for this layer
    const qHole = qConfig[k] ?? -1;
    const Q = [];
    if (qHole !== -1) {
      for (let i = 0; i < k - 1; i++) {
        Q[i] = res(pigAx[pNew], holeAx[qHole][i][pNew], pNew * n + qHole);
      }
    }
    for (let H = 0; H < (1 << n); H++) {
      if (popcount(H) !== targetSize) continue;
      const missing = [];
      for (let h = 0; h < n; h++) if (!((H >> h) & 1)) missing.push(h);
      let cur;
      if (qHole !== -1 && !((H >> qHole) & 1)) {
        // Use Q for qHole first!
        cur = P.get(`${k - 1},${H | (1 << qHole)}`);
        for (let i = 0; i < k - 1; i++) {
          cur = res(cur, Q[i], i * n + qHole);
        }
        for (const h of missing) {
          if (h === qHole) continue;
          let c = P.get(`${k - 1},${H | (1 << h)}`);
          for (let i = 0; i < k - 1; i++) c = res(c, holeAx[h][i][pNew], i * n + h);
          cur = res(cur, c, pNew * n + h);
        }
      } else {
        cur = pigAx[pNew];
        for (const h of missing) {
          let c = P.get(`${k - 1},${H | (1 << h)}`);
          for (let i = 0; i < k - 1; i++) c = res(c, holeAx[h][i][pNew], i * n + h);
          cur = res(cur, c, pNew * n + h);
        }
      }
      P.set(`${k},${H}`, cur);
    }
  }
  return { php, nodes };
}

console.log('PHP(5,4) standard BT:', buildBussTuranWithQ(5, 4, {}).nodes.length);
console.log('PHP(5,4) BT + Q at k=3 (h=3):', buildBussTuranWithQ(5, 4, { 3: 3 }).nodes.length);
console.log('PHP(5,4) BT + Q at k=3,4:', buildBussTuranWithQ(5, 4, { 3: 3, 4: 3 }).nodes.length);

// =========================================================================
// PART 3: WAIT A SECOND!! What about **SYMMETRY / PARTIAL CLAUSE SHARING**?!
// Look at Q_2(0, 3) = {20, 21, 22, -03} and Q_2(1, 3) = {20, 21, 22, -13}!
// Notice we ONLY resolved P_2 with ONE hole axiom!
// What if we resolve P(2, {0,1,3}) with hole-3 axioms BEFORE resolving with P_1?!
// Wait: let's test **GENERALIZED ORDERING** inside the DP!
// In Buss-Turan, to get P(k, H) from {P(k-1, H u {h})}, we always resolve hole-by-hole.
// What if we resolve PIGEON-BY-PIGEON across the missing holes instead?!
// WAIT A SECOND!! CHECK THAT!!
// Suppose at k=3, H={0,1} (missing holes 2, 3), pigeons 0, 1, 2:
// Instead of:
//   eliminate 02, 12 from P(2, {0,1,2}) -> get -22
//   eliminate 03, 13 from P(2, {0,1,3}) -> get -23
//   resolve with P_2
// What if we eliminate pigeon 0 FIRST, or pigeon 1 FIRST?!
// Let's write a general **Exact / Heuristic DAG Synthesizer** for the subproblem:
//   "Given layer k-1 clauses P(k-1, *), P_{k-1}, and hole axioms, derive all layer k clauses P(k, *)
//    in MINIMUM resolution steps!"
// =========================================================================
function analyzeLayerSubproblems() {
  // For PHP(5, 4):
  // Layer k=2 -> k=3: inputs are 4 clauses P(2, H) (|H|=3), P_2, and 8 hole axioms (0,2) and (1,2).
  //   Targets: 6 clauses P(3, H) (|H|=2).
  //   Standard BT: 36 steps. With Q_2(3): 35 steps!
  // Layer k=3 -> k=4: inputs are 6 clauses P(3, H) (|H|=2), P_3, and 12 hole axioms (0,3),(1,3),(2,3).
  //   Targets: 4 clauses P(4, H) (|H|=1).
  //   Standard BT: 48 steps.
  // Layer k=4 -> k=5: inputs are 4 clauses P(4, H) (|H|=1), P_4, and 16 hole axioms.
  //   Target: empty clause.
  //   Standard BT: 20 steps.
  // WAIT A SECOND!!
  // Look at Layer k=4 -> k=5 (20 steps):
  //   We have 4 clauses P(4, {j}) of size 4, P_4 of size 4, and 16 binary clauses {-ij, -4j}.
  //   ALL 16 binary clauses MUST be used (each appears in PHP(5,4) nowhere else!).
  //   Wait: 16 binary clauses + 4 P(4, {j}) + 1 P_4 = 21 input clauses!
  //   Every binary resolution merges 2 clauses into 1 (reducing component count by 1)!
  //   If all 21 inputs must be combined into 1 output (empty clause), you MUST take AT LEAST 21 - 1 = **20 STEPS**!!
  console.log('\n=== FUNDAMENTAL LOWER BOUND ON LAYER k=5 ===');
  console.log('21 distinct inputs (16 hole-4 axioms + 4 P(4,{j}) + P_4) -> 1 output => AT LEAST 20 steps! BT = 20 (EXACT OPTIMUM!)');
}

analyzeLayerSubproblems();
