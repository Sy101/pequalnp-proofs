// Hybrid-start & Non-regular / Cut-Insertion + 2-Step Rewire + Genetic/Beam Proof Optimizer
// Tests whether ANY non-Buss-Turan starting proof (hole-first, hybrid, CDCL, random) + SA/rewire
// can beat 58 on PHP(4,3) or 156 on PHP(5,4)!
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
function bits(mask, len) {
  const a = [];
  for (let i = 0; i < len; i++) if ((mask >> i) & 1) a.push(i);
  return a;
}
function resolveMask(a, b, v) {
  const bit = 1 << v;
  if ((a.pos & bit) && (b.neg & bit)) return { pos: (a.pos & ~bit) | b.pos, neg: a.neg | (b.neg & ~bit), sw: false };
  if ((b.pos & bit) && (a.neg & bit)) return { pos: (b.pos & ~bit) | a.pos, neg: b.neg | (a.neg & ~bit), sw: true };
  return null;
}

// Build a proof from ANY (A, H) hypergraph policy (pigeon-step OR hole-step at each state)
function buildHyperProof(m, n, chooseAction) {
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
  const holeAx = Array.from({ length: n }, () => Array.from({ length: m }, () => new Int32Array(m).fill(-1)));
  for (let j = 0; j < n; j++)
    for (let i1 = 0; i1 < m; i1++)
      for (let i2 = i1 + 1; i2 < m; i2++) {
        const neg = (1 << (i1 * n + j)) | (1 << (i2 * n + j));
        const id = addNode(0, neg, -1, -1, -1);
        holeAx[j][i1][i2] = id; holeAx[j][i2][i1] = id;
      }
  function res(id1, id2, v) {
    const r = resolveMask(nodes[id1], nodes[id2], v);
    if (!r) throw new Error(`Bad res on v=${v}`);
    return r.sw ? addNode(r.pos, r.neg, id2, id1, v) : addNode(r.pos, r.neg, id1, id2, v);
  }

  const allH = (1 << n) - 1;
  const memo = new Map();

  function derive(A, H) {
    const key = `${A},${H}`;
    if (memo.has(key)) return memo.get(key);
    const pList = bits(A, m);
    if (pList.length === 1) {
      memo.set(key, pigAx[pList[0]]);
      return pigAx[pList[0]];
    }
    const missH = bits(allH ^ H, n);
    const act = chooseAction(pList, missH, A, H);
    let out;
    if (act.type === 'p') {
      const p = act.idx;
      const restP = pList.filter(x => x !== p);
      let cur = pigAx[p];
      for (const h of missH) {
        let c = derive(A ^ (1 << p), H | (1 << h));
        for (const i of restP) c = res(c, holeAx[h][i][p], i * n + h);
        cur = res(cur, c, p * n + h);
      }
      out = cur;
    } else {
      // Hole step on h in missH!
      // Order pigeons pList = [p_0, p_1, ..., p_k] (length k+1).
      // Branch tree:
      //   query p_0: if 1 -> query p_1..p_k -> child(A\{p_0}, H u {h})
      //   if 0 -> query p_1: if 1 -> query p_2..p_k -> child(A\{p_1}, H u {h})
      //   ...
      //   if p_0=..=p_{k-1}=0 -> child(A\{p_k}, H u {h})!
      const h = act.idx;
      const k = pList.length - 1;
      // Start from bottom (p_0=..=p_{k-1}=0): child(A\{p_k})
      let cur = derive(A ^ (1 << pList[k]), H | (1 << h));
      for (let r = k - 1; r >= 0; r--) {
        // Build right branch for p_r = 1: start from child(A\{p_r}), kill p_{r+1}..p_k with holeAx[h][p_r][p_t]
        let br = derive(A ^ (1 << pList[r]), H | (1 << h));
        for (let t = r + 1; t <= k; t++) {
          br = res(br, holeAx[h][pList[r]][pList[t]], pList[t] * n + h);
        }
        // Now br has -p_r,h and cur has +p_r,h! Resolve on (p_r, h)!
        cur = res(cur, br, pList[r] * n + h);
      }
      out = cur;
    }
    memo.set(key, out);
    return out;
  }

  const root = derive((1 << m) - 1, 0);
  // Prune unreachable
  const used = new Uint8Array(nodes.length);
  const st = [root]; used[root] = 1;
  while (st.length) {
    const u = st.pop(), nd = nodes[u];
    if (nd.p1 !== -1) {
      if (!used[nd.p1]) { used[nd.p1] = 1; st.push(nd.p1); }
      if (!used[nd.p2]) { used[nd.p2] = 1; st.push(nd.p2); }
    }
  }
  const pruned = [], r2 = new Int32Array(nodes.length).fill(-1);
  for (let i = 0; i < nodes.length; i++) {
    if (!used[i]) continue;
    r2[i] = pruned.length;
    const nd = nodes[i];
    pruned.push(nd.p1 === -1 ? { ...nd } : { ...nd, p1: r2[nd.p1], p2: r2[nd.p2] });
  }
  return { php, nodes: pruned };
}

// Verify pure hole-first and hybrids on PHP(4,3) and PHP(5,4)!
for (const [m, n] of [[4, 3], [5, 4]]) {
  const pf = buildHyperProof(m, n, (pL, mH) => ({ type: 'p', idx: pL[pL.length - 1] }));
  const hf = buildHyperProof(m, n, (pL, mH) => ({ type: 'h', idx: mH[0] }));
  const h1 = buildHyperProof(m, n, (pL, mH) => pL.length === m ? { type: 'h', idx: mH[0] } : { type: 'p', idx: pL[pL.length - 1] });
  const h2 = buildHyperProof(m, n, (pL, mH) => pL.length === 3 ? { type: 'h', idx: mH[0] } : { type: 'p', idx: pL[pL.length - 1] });
  console.log(`PHP(${m},${n}): pigeon-first=${pf.nodes.length}, hole-first=${hf.nodes.length}, h-at-top=${h1.nodes.length}, h-at-k3=${h2.nodes.length}`);
}

// =========================================================================
// PART 2: EXACT SHORTEST PROOF SEARCH FOR PHP(3, 2) IN <= 9 RESOLUTION STEPS!
// Remember PHP(3,2) has ONLY 73 non-tautological clauses in its ENTIRE resolution closure!
// Let's check using a fast IDA* / branch-and-bound + exact check whether <= 9 steps is possible!
// Wait: for PHP(3,2) = 9 axioms, every axiom must be used!
// In a resolution DAG with 9 axioms and R resolution steps:
// Each axiom has out-degree >= 1, and each internal node (except empty) has out-degree >= 1,
// and total in-degree of all R internal nodes is 2*R!
// Wait: 9 axioms + (R - 1) non-empty internal nodes MUST all have out-degree >= 1!
// So sum of out-degrees >= 9 + (R - 1) = R + 8!
// Since sum of out-degrees = sum of in-degrees = 2*R:
//   2*R >= R + 8  ==>  R >= 8!!
// So R = 8 or R = 9 are the ONLY numbers below 10!
// Let's check R = 8 and R = 9 EXHAUSTIVELY on PHP(3, 2) right now!
// =========================================================================
function checkPHP32Exact() {
  const php = makePHP(3, 2);
  // Actually, if R = 8: 2*8 = 16 edges, and 9 + 7 = 16 nodes must have out-deg >= 1,
  // so EVERY SINGLE node (all 9 axioms and all 7 internal nodes) has out-deg EXACTLY 1 (a pure TREE)!
  // And we ALREADY PROVED via exact DP that minimum TREE-like resolution of PHP(3,2) is 10!!
  // Wait: what about R = 9?!
  // If R = 9: 2*9 = 18 edges, and 9 + 8 = 17 nodes have out-deg >= 1!
  // So AT MOST ONE node (either an axiom or an internal node) has out-deg 2, and ALL OTHER 16 nodes have out-deg 1!
  // Wait: if an AXIOM has out-deg 2, it's STILL a TREE (with 10 leaves -> impossible, min tree is 10 res = 11 leaves)!
  // WAIT A SECOND!!
  // READ THAT AGAIN!!
  // If an internal node C has out-deg 2 (and all other nodes have out-deg 1), then unrolling C gives a TREE with:
  //   tree_res = 9 + size(subtree(C))!
  // Since min tree_res = 10, if C is reused twice, subtree(C) has >= 1 res step, so tree_res >= 10!
  // Wait: C must be derived in `s` steps (using `s + 1` axioms), AND the remaining `9 - s` steps use C twice
  // plus the remaining `9 - (s + 1) = 8 - s` axioms (each ONCE) to make a tree with `1 + (9 - s)` leaves!
  // Check the leaf count!
  // Remaining tree has `9 - s` internal nodes => `(9 - s) + 1 = 10 - s` leaves!
  // Those leaves consist of: 2 copies of C + the remaining `8 - s` axioms => `2 + (8 - s) = 10 - s` leaves!
  // OMG! THAT MEANS FOR R = 9 TO EXIST, THERE MUST BE A SINGLE CLAUSE `C` DERIVED FROM A SUBSET `S` OF `s+1` AXIOMS (in `s` steps),
  // SUCH THAT REPLACING `S` BY TWO COPIES OF `C` (plus the remaining `8 - s` axioms, each used ONCE!) HAS A TREE REFUTATION IN `9 - s` STEPS!!
  // Let's check EVERY possible clause C (all 64 non-axiom clauses of PHP(3,2)!) in 0.05 seconds!!

  const axList = php.axioms.map(([p, ng]) => ({ pos: p, neg: ng }));
  // Generate all clauses derivable as a TREE from subsets of axioms, recording (clause, mask_of_axioms_used, steps)
  const byMask = new Map(); // mask -> Map(clauseKey -> {pos, neg})
  for (let i = 0; i < 9; i++) {
    const m = 1 << i;
    const mp = new Map();
    mp.set(maskKey(axList[i].pos, axList[i].neg), axList[i]);
    byMask.set(m, mp);
  }
  // DP over subsets of axioms of size 2..9! Only 2^9 = 512 subsets!!
  const allMasks = [];
  for (let m = 1; m < 512; m++) allMasks.push(m);
  allMasks.sort((a, b) => popcount(a) - popcount(b));

  for (const m of allMasks) {
    if (popcount(m) <= 1) continue;
    const mp = new Map();
    for (let sub = (m - 1) & m; sub > 0; sub = (sub - 1) & m) {
      const other = m ^ sub;
      if (sub > other) continue;
      const m1 = byMask.get(sub), m2 = byMask.get(other);
      if (!m1 || !m2) continue;
      for (const a of m1.values()) {
        for (const b of m2.values()) {
          let pivs = (a.pos & b.neg) | (b.pos & a.neg);
          while (pivs) {
            const bit = pivs & -pivs; pivs ^= bit;
            const v = 31 - Math.clz32(bit);
            const r = resolveMask(a, b, v);
            // Allow even tautologies just to be 100% rigorous!
            const k = maskKey(r.pos, r.neg);
            if (!mp.has(k)) mp.set(k, { pos: r.pos, neg: r.neg });
          }
        }
      }
    }
    byMask.set(m, mp);
  }

  console.log('\n=== EXACT PHP(3,2) R <= 9 PROOF CHECK ===');
  console.log('R = 8 (pure tree using each axiom once) derives empty?', byMask.get(511).has(0));

  // Check R = 9: pick ANY subset S (2 <= |S| <= 8), ANY clause C in byMask[S],
  // and check if (remaining axioms 511^S) + {C, C} has a tree refutation using each leaf ONCE!
  let found9 = false;
  for (let S = 1; S < 511 && !found9; S++) {
    const sSz = popcount(S);
    if (sSz < 2 || sSz > 8) continue;
    const rem = 511 ^ S;
    const mpS = byMask.get(S);
    // For each C in mpS, split rem into rem1 | rem2 (disjoint, possibly empty)
    // and check if we can resolve C with byMask[rem1] -> X, C with byMask[rem2] -> Y, and X with Y -> empty?
    // Even simpler: compute byMask2 for {remaining axioms} union {C_copy1, C_copy2} (at most 9 items => 2^9 = 512)!
    // Actually we can check ALL splits: in a tree with leaves (rem_axioms, C1, C2),
    // find the LCA of C1 and C2! The subtree of LCA has leaves = C1 + C2 + subset T of rem!
    // Wait: let's just check if byMask[rem1] (or empty=C itself) resolves with C to produce X,
    // and byMask[rem2] resolves with C to produce Y, and X resolves with Y? No, outside LCA there could be more of rem!
    // Just run subset DP on the `10 - sSz` items (remaining axioms + C1 + C2)!!
    // Since sSz >= 2, `10 - sSz <= 8`, so at most 2^8 = 256 subsets!! Instant!!
    const remIdx = bits(rem, 9);
    for (const C of mpS.values()) {
      const items = remIdx.map(i => axList[i]);
      items.push(C, C);
      const K = items.length; // <= 9
      const subMap = Array.from({ length: 1 << K }, () => new Map());
      for (let i = 0; i < K; i++) subMap[1 << i].set(maskKey(items[i].pos, items[i].neg), items[i]);
      for (let mask = 1; mask < (1 << K); mask++) {
        if (popcount(mask) <= 1) continue;
        const mp = subMap[mask];
        for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
          const oth = mask ^ sub;
          if (sub > oth) continue;
          const m1 = subMap[sub], m2 = subMap[oth];
          if (m1.size === 0 || m2.size === 0) continue;
          for (const a of m1.values()) {
            for (const b of m2.values()) {
              let pivs = (a.pos & b.neg) | (b.pos & a.neg);
              while (pivs) {
                const bit = pivs & -pivs; pivs ^= bit;
                const v = 31 - Math.clz32(bit);
                const r = resolveMask(a, b, v);
                if (r.pos & r.neg) continue; //Wait: tautology can't help in 1-use tree? Keep non-taut first!
                const k = maskKey(r.pos, r.neg);
                if (!mp.has(k)) mp.set(k, { pos: r.pos, neg: r.neg });
              }
            }
          }
        }
      }
      if (subMap[(1 << K) - 1].has(0)) {
        console.log('OMG FOUND R=9 FOR PHP(3,2)!! S=', S, 'C=', C);
        found9 = true;
        break;
      }
    }
  }
  console.log('R = 9 exists for PHP(3,2)?', found9);
}

checkPHP32Exact();
