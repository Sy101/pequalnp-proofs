// Final comprehensive sweep:
// 1. Test Tunneling SA + Rewire + RPI + LU starting from:
//    - BT 156
//    - h-at-k3 (161)
//    - hole-first (174)
//    - multiple non-regular CDCL proofs
// 2. Test injecting ALL possible 1-step axiom resolvents Q_p(i, h) = res(P_p, -ih v -ph)
//    into the DAG before running SA/rewire!
'use strict';

function makePHP(m, n) {
  const numVars = m * n;
  const axioms = [];
  for (let i = 0; i < m; i++) {
    let pos = 0;
    for (let j = 0; j < n; j++) pos |= (1 << (i * n + j));
    axioms.push([pos, 0]);
  }
  for (let j = 0; j < n; j++)
    for (let i1 = 0; i1 < m; i1++)
      for (let i2 = i1 + 1; i2 < m; i2++)
        axioms.push([0, (1 << (i1 * n + j)) | (1 << (i2 * n + j))]);
  return { m, n, numVars, axioms };
}

function maskKey(pos, neg) { return pos * 1048576 + neg; }
function popcount(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24;
}
function bits(mask, len) { const a = []; for (let i = 0; i < len; i++) if ((mask >> i) & 1) a.push(i); return a; }
function resolveMask(a, b, v) {
  const bit = 1 << v;
  if ((a.pos & bit) && (b.neg & bit)) return { pos: (a.pos & ~bit) | b.pos, neg: a.neg | (b.neg & ~bit), sw: false };
  if ((b.pos & bit) && (a.neg & bit)) return { pos: (b.pos & ~bit) | a.pos, neg: b.neg | (a.neg & ~bit), sw: true };
  return null;
}

function cleanAndVerify(rawNodes, rootId) {
  const n = rawNodes.length;
  const vis = new Uint8Array(n);
  const order = [];
  let hasCycle = false;
  function dfs(u) {
    if (vis[u] === 2) return;
    if (vis[u] === 1) { hasCycle = true; return; }
    vis[u] = 1;
    const nd = rawNodes[u];
    if (nd.p1 !== -1) { dfs(nd.p1); dfs(nd.p2); }
    vis[u] = 2;
    order.push(u);
  }
  dfs(rootId);
  if (hasCycle) return null;

  const map = new Map();
  const remap = new Int32Array(n).fill(-1);
  const out = [];
  for (const u of order) {
    const nd = rawNodes[u];
    if (nd.p1 === -1) {
      const k = maskKey(nd.pos, nd.neg);
      if (map.has(k)) remap[u] = map.get(k);
      else { const id = out.length; out.push({ pos: nd.pos, neg: nd.neg, p1: -1, p2: -1, v: -1 }); map.set(k, id); remap[u] = id; }
    } else {
      const i1 = remap[nd.p1], i2 = remap[nd.p2];
      const a = out[i1], b = out[i2], bit = 1 << nd.v;
      const aPos = (a.pos & bit) !== 0, aNeg = (a.neg & bit) !== 0;
      const bPos = (b.pos & bit) !== 0, bNeg = (b.neg & bit) !== 0;
      let resId = -1;
      if (aPos && bNeg) {
        const pos = (a.pos & ~bit) | b.pos, neg = a.neg | (b.neg & ~bit), k = maskKey(pos, neg);
        if (map.has(k)) resId = map.get(k);
        else { resId = out.length; out.push({ pos, neg, p1: i1, p2: i2, v: nd.v }); map.set(k, resId); }
      } else if (bPos && aNeg) {
        const pos = (b.pos & ~bit) | a.pos, neg = b.neg | (a.neg & ~bit), k = maskKey(pos, neg);
        if (map.has(k)) resId = map.get(k);
        else { resId = out.length; out.push({ pos, neg, p1: i2, p2: i1, v: nd.v }); map.set(k, resId); }
      } else if (!aPos && !aNeg) resId = i1;
      else if (!bPos && !bNeg) resId = i2;
      else return null;
      remap[u] = resId;
    }
  }
  const finalRoot = remap[rootId];
  if (out[finalRoot].pos !== 0 || out[finalRoot].neg !== 0) return null;

  const used = new Uint8Array(out.length);
  const st = [finalRoot]; used[finalRoot] = 1;
  while (st.length) {
    const x = st.pop(), nd = out[x];
    if (nd.p1 !== -1) {
      if (!used[nd.p1]) { used[nd.p1] = 1; st.push(nd.p1); }
      if (!used[nd.p2]) { used[nd.p2] = 1; st.push(nd.p2); }
    }
  }
  const pruned = [], r2 = new Int32Array(out.length).fill(-1);
  for (let i = 0; i < out.length; i++) {
    if (!used[i]) continue;
    r2[i] = pruned.length;
    const nd = out[i];
    pruned.push(nd.p1 === -1 ? { ...nd } : { ...nd, p1: r2[nd.p1], p2: r2[nd.p2] });
  }
  return pruned;
}

function buildHyperProof(m, n, chooseAction) {
  const php = makePHP(m, n);
  const nodes = [];
  const map = new Map();
  function addNode(pos, neg, p1, p2, v) {
    const k = maskKey(pos, neg);
    if (map.has(k)) return map.get(k);
    const id = nodes.length; nodes.push({ pos, neg, p1, p2, v }); map.set(k, id); return id;
  }
  const pigAx = [];
  for (let i = 0; i < m; i++) { let pos = 0; for (let j = 0; j < n; j++) pos |= (1 << (i * n + j)); pigAx.push(addNode(pos, 0, -1, -1, -1)); }
  const holeAx = Array.from({ length: n }, () => Array.from({ length: m }, () => new Int32Array(m).fill(-1)));
  for (let j = 0; j < n; j++)
    for (let i1 = 0; i1 < m; i1++)
      for (let i2 = i1 + 1; i2 < m; i2++) {
        const id = addNode(0, (1 << (i1 * n + j)) | (1 << (i2 * n + j)), -1, -1, -1);
        holeAx[j][i1][i2] = id; holeAx[j][i2][i1] = id;
      }
  function res(id1, id2, v) {
    const r = resolveMask(nodes[id1], nodes[id2], v);
    return r.sw ? addNode(r.pos, r.neg, id2, id1, v) : addNode(r.pos, r.neg, id1, id2, v);
  }
  const allH = (1 << n) - 1, memo = new Map();
  function derive(A, H) {
    const key = `${A},${H}`;
    if (memo.has(key)) return memo.get(key);
    const pList = bits(A, m);
    if (pList.length === 1) { memo.set(key, pigAx[pList[0]]); return pigAx[pList[0]]; }
    const missH = bits(allH ^ H, n);
    const act = chooseAction(pList, missH, A, H);
    let out;
    if (act.type === 'p') {
      const p = act.idx, restP = pList.filter(x => x !== p);
      let cur = pigAx[p];
      for (const h of missH) {
        let c = derive(A ^ (1 << p), H | (1 << h));
        for (const i of restP) c = res(c, holeAx[h][i][p], i * n + h);
        cur = res(cur, c, p * n + h);
      }
      out = cur;
    } else {
      const h = act.idx, k = pList.length - 1;
      let cur = derive(A ^ (1 << pList[k]), H | (1 << h));
      for (let r = k - 1; r >= 0; r--) {
        let br = derive(A ^ (1 << pList[r]), H | (1 << h));
        for (let t = r + 1; t <= k; t++) br = res(br, holeAx[h][pList[r]][pList[t]], pList[t] * n + h);
        cur = res(cur, br, pList[r] * n + h);
      }
      out = cur;
    }
    memo.set(key, out); return out;
  }
  const root = derive((1 << m) - 1, 0);
  return { php, nodes: cleanAndVerify(nodes, root) };
}

function generateAllSwapMoves(nodes) {
  const moves = [];
  for (let w = 0; w < nodes.length; w++) {
    const nw = nodes[w];
    if (nw.p1 === -1) continue;
    const v = nw.v, vbit = 1 << v;
    for (let side = 0; side < 2; side++) {
      const y = side === 0 ? nw.p1 : nw.p2, c = side === 0 ? nw.p2 : nw.p1;
      const ny = nodes[y];
      if (ny.p1 === -1) continue;
      const a = ny.p1, b = ny.p2, u = ny.v;
      if (u === v) continue;
      const ubit = 1 << u, na = nodes[a], nb = nodes[b], nc = nodes[c];
      const aHasV = side === 0 ? ((na.pos & vbit) !== 0) : ((na.neg & vbit) !== 0);
      const bHasV = side === 0 ? ((nb.pos & vbit) !== 0) : ((nb.neg & vbit) !== 0);
      const cHasPosU = (nc.pos & ubit) !== 0, cHasNegU = (nc.neg & ubit) !== 0;

      if (aHasV && !bHasV && !cHasNegU) {
        const r1 = resolveMask(na, nc, v);
        if (r1 && !(r1.pos & r1.neg)) moves.push({ type: 'swap1', w, a, b, c, u, v, which: 0 });
      }
      if (!aHasV && bHasV && !cHasPosU) {
        const r1 = resolveMask(nb, nc, v);
        if (r1 && !(r1.pos & r1.neg)) moves.push({ type: 'swap1', w, a, b, c, u, v, which: 1 });
      }
      if (aHasV && bHasV && !cHasPosU && !cHasNegU) {
        const r1 = resolveMask(na, nc, v), r2 = resolveMask(nb, nc, v);
        if (r1 && r2 && !(r1.pos & r1.neg) && !(r2.pos & r2.neg)) moves.push({ type: 'swap2', w, a, b, c, u, v });
      }
    }
  }
  return moves;
}

function applyOneSwap(nodes, mv) {
  const copy = nodes.map(nd => ({ ...nd }));
  const { w, a, b, c, u, v } = mv;
  if (mv.type === 'swap1') {
    const target = mv.which === 0 ? a : b;
    const r1 = resolveMask(copy[target], copy[c], v);
    const yNew = copy.length;
    copy.push({ pos: r1.pos, neg: r1.neg, p1: r1.sw ? c : target, p2: r1.sw ? target : c, v });
    copy[w] = mv.which === 0 ? { ...copy[w], p1: yNew, p2: b, v: u } : { ...copy[w], p1: a, p2: yNew, v: u };
  } else {
    const r1 = resolveMask(copy[a], copy[c], v), r2 = resolveMask(copy[b], copy[c], v);
    const y1 = copy.length; copy.push({ pos: r1.pos, neg: r1.neg, p1: r1.sw ? c : a, p2: r1.sw ? a : c, v });
    const y2 = copy.length; copy.push({ pos: r2.pos, neg: r2.neg, p1: r2.sw ? c : b, p2: r2.sw ? b : c, v });
    copy[w] = { ...copy[w], p1: y1, p2: y2, v: u };
  }
  return copy;
}

function makeRng(seed) {
  let s = seed >>> 0;
  return () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s >>>= 0; s ^= s << 5; s >>>= 0; return (s >>> 0) / 4294967296; };
}

function runSA(label, initNodes, iters, seed) {
  let cur = initNodes, best = initNodes;
  const rng = makeRng(seed);
  let temp = 3.0;
  const cool = Math.pow(0.05 / 3.0, 1 / iters);
  for (let it = 0; it < iters; it++) {
    let next = null;
    const r = rng();
    if (r < 0.35) {
      const burst = 2 + Math.floor(rng() * 4);
      let tmp = cur;
      for (let b = 0; b < burst; b++) {
        const mvs = generateAllSwapMoves(tmp);
        if (!mvs.length) break;
        const nxt = cleanAndVerify(applyOneSwap(tmp, mvs[Math.floor(rng() * mvs.length)]), tmp.length - 1);
        if (!nxt) break;
        tmp = nxt;
      }
      next = tmp;
    } else {
      const mvs = generateAllSwapMoves(cur);
      if (mvs.length) next = cleanAndVerify(applyOneSwap(cur, mvs[Math.floor(rng() * mvs.length)]), cur.length - 1);
    }
    if (!next || next.length > best.length + 16) continue;
    const d = next.length - cur.length;
    if (d <= 0 || rng() < Math.exp(-d / temp)) {
      cur = next;
      if (cur.length < best.length) {
        best = cur;
        console.log(`  [${label} s=${seed} it=${it}] NEW BEST = ${best.length}`);
      }
    }
    temp *= cool;
  }
  console.log(`>>> ${label} (init=${initNodes.length}) BEST = ${best.length}`);
  return best;
}

const starts = [
  ['h-at-k3', buildHyperProof(5, 4, (pL, mH) => pL.length === 3 ? { type: 'h', idx: mH[0] } : { type: 'p', idx: pL[pL.length - 1] }).nodes],
  ['h-at-k4', buildHyperProof(5, 4, (pL, mH) => pL.length === 4 ? { type: 'h', idx: mH[0] } : { type: 'p', idx: pL[pL.length - 1] }).nodes],
  ['hole-first', buildHyperProof(5, 4, (pL, mH) => ({ type: 'h', idx: mH[0] })).nodes],
];

for (const [label, nodes] of starts) {
  runSA(label, nodes, 15000, 7777);
}
