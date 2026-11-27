// Improved SA over Resolution DAGs: unrestricted swap1 + swap2 + direct rewire + subsumption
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

function buildBussTuran(m, n) {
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
    for (let H = 0; H < (1 << n); H++) {
      if (popcount(H) !== targetSize) continue;
      const missing = [];
      for (let h = 0; h < n; h++) if (!((H >> h) & 1)) missing.push(h);
      let cur = pigAx[pNew];
      for (const h of missing) {
        let c = P.get(`${k - 1},${H | (1 << h)}`);
        for (let i = 0; i < k - 1; i++) c = res(c, holeAx[h][i][pNew], i * n + h);
        cur = res(cur, c, pNew * n + h);
      }
      P.set(`${k},${H}`, cur);
    }
  }
  return { php, nodes };
}

function cleanAndVerify(php, rawNodes, rootId) {
  const n = rawNodes.length;
  const vis = new Uint8Array(n);
  const order = [];
  let hasCycle = false;
  function dfs(u) {
    if (vis[u] === 2) return;
    if (vis[u] === 1) { hasCycle = true; return; }
    vis[u] = 1;
    const nd = rawNodes[u];
    if (nd.p1 !== -1) {
      dfs(nd.p1);
      dfs(nd.p2);
    }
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
      if (map.has(k)) {
        remap[u] = map.get(k);
      } else {
        const id = out.length;
        out.push({ pos: nd.pos, neg: nd.neg, p1: -1, p2: -1, v: -1 });
        map.set(k, id);
        remap[u] = id;
      }
    } else {
      const i1 = remap[nd.p1];
      const i2 = remap[nd.p2];
      const a = out[i1], b = out[i2];
      const bit = 1 << nd.v;
      const aPos = (a.pos & bit) !== 0, aNeg = (a.neg & bit) !== 0;
      const bPos = (b.pos & bit) !== 0, bNeg = (b.neg & bit) !== 0;

      let resId = -1;
      if (aPos && bNeg) {
        const pos = (a.pos & ~bit) | b.pos;
        const neg = a.neg | (b.neg & ~bit);
        const k = maskKey(pos, neg);
        if (map.has(k)) resId = map.get(k);
        else {
          resId = out.length;
          out.push({ pos, neg, p1: i1, p2: i2, v: nd.v });
          map.set(k, resId);
        }
      } else if (bPos && aNeg) {
        const pos = (b.pos & ~bit) | a.pos;
        const neg = b.neg | (a.neg & ~bit);
        const k = maskKey(pos, neg);
        if (map.has(k)) resId = map.get(k);
        else {
          resId = out.length;
          out.push({ pos, neg, p1: i2, p2: i1, v: nd.v });
          map.set(k, resId);
        }
      } else if (!aPos && !aNeg) {
        resId = i1;
      } else if (!bPos && !bNeg) {
        resId = i2;
      } else {
        return null;
      }
      remap[u] = resId;
    }
  }

  const finalRoot = remap[rootId];
  const rootClause = out[finalRoot];
  if (rootClause.pos !== 0 || rootClause.neg !== 0) return null;

  const used = new Uint8Array(out.length);
  const st = [finalRoot];
  used[finalRoot] = 1;
  while (st.length) {
    const x = st.pop();
    const nd = out[x];
    if (nd.p1 !== -1) {
      if (!used[nd.p1]) { used[nd.p1] = 1; st.push(nd.p1); }
      if (!used[nd.p2]) { used[nd.p2] = 1; st.push(nd.p2); }
    }
  }
  const pruned = [];
  const r2 = new Int32Array(out.length).fill(-1);
  for (let i = 0; i < out.length; i++) {
    if (!used[i]) continue;
    r2[i] = pruned.length;
    const nd = out[i];
    if (nd.p1 === -1) pruned.push({ pos: nd.pos, neg: nd.neg, p1: -1, p2: -1, v: -1 });
    else pruned.push({ pos: nd.pos, neg: nd.neg, p1: r2[nd.p1], p2: r2[nd.p2], v: nd.v });
  }
  return pruned;
}

function strictVerify(php, nodes) {
  const axSet = new Set(php.axioms.map(([p, n]) => maskKey(p, n)));
  for (let i = 0; i < nodes.length; i++) {
    const nd = nodes[i];
    if (nd.p1 === -1) {
      if (!axSet.has(maskKey(nd.pos, nd.neg))) throw new Error(`Bad axiom at ${i}`);
    } else {
      if (nd.p1 < 0 || nd.p1 >= i || nd.p2 < 0 || nd.p2 >= i) throw new Error(`Bad parent at ${i}`);
      const a = nodes[nd.p1], b = nodes[nd.p2];
      const bit = 1 << nd.v;
      if (!(a.pos & bit) || !(b.neg & bit)) throw new Error(`Bad pivot at ${i}`);
      if (((a.pos & ~bit) | b.pos) !== nd.pos || (a.neg | (b.neg & ~bit)) !== nd.neg) {
        throw new Error(`Bad resolvent at ${i}`);
      }
    }
  }
  const last = nodes[nodes.length - 1];
  if (last.pos !== 0 || last.neg !== 0) throw new Error('Not empty');
  return true;
}

function generateMoves(nodes) {
  const moves = [];
  const map = new Map();
  for (let i = 0; i < nodes.length; i++) map.set(maskKey(nodes[i].pos, nodes[i].neg), i);

  for (let w = 0; w < nodes.length; w++) {
    const nw = nodes[w];
    if (nw.p1 === -1) continue;
    const v = nw.v;
    const vbit = 1 << v;

    for (let side = 0; side < 2; side++) {
      const y = side === 0 ? nw.p1 : nw.p2;
      const c = side === 0 ? nw.p2 : nw.p1;
      const ny = nodes[y];
      if (ny.p1 === -1) continue;
      const a = ny.p1, b = ny.p2, u = ny.v;
      if (u === v) continue;
      const ubit = 1 << u;
      const na = nodes[a], nb = nodes[b], nc = nodes[c];

      const aHasV = side === 0 ? ((na.pos & vbit) !== 0) : ((na.neg & vbit) !== 0);
      const bHasV = side === 0 ? ((nb.pos & vbit) !== 0) : ((nb.neg & vbit) !== 0);

      const cHasPosU = (nc.pos & ubit) !== 0;
      const cHasNegU = (nc.neg & ubit) !== 0;

      if (aHasV && !bHasV && !cHasNegU) {
        const r1 = resolveMask(na, nc, v);
        if (r1 && !(r1.pos & r1.neg)) {
          moves.push({ type: 'swap1', w, a, b, c, u, v, side, which: 0, exists: map.has(maskKey(r1.pos, r1.neg)) });
        }
      }
      if (!aHasV && bHasV && !cHasPosU) {
        const r1 = resolveMask(nb, nc, v);
        if (r1 && !(r1.pos & r1.neg)) {
          moves.push({ type: 'swap1', w, a, b, c, u, v, side, which: 1, exists: map.has(maskKey(r1.pos, r1.neg)) });
        }
      }
      if (aHasV && bHasV && !cHasPosU && !cHasNegU) {
        const r1 = resolveMask(na, nc, v);
        const r2 = resolveMask(nb, nc, v);
        if (r1 && r2 && !(r1.pos & r1.neg) && !(r2.pos & r2.neg)) {
          const e1 = map.has(maskKey(r1.pos, r1.neg));
          const e2 = map.has(maskKey(r2.pos, r2.neg));
          moves.push({ type: 'swap2', w, a, b, c, u, v, side, exists: e1 || e2 });
        }
      }
    }
  }
  return moves;
}

function applyMove(php, nodes, mv) {
  const copy = nodes.map(nd => ({ ...nd }));
  const { w, a, b, c, u, v } = mv;
  if (mv.type === 'swap1') {
    if (mv.which === 0) {
      const r1 = resolveMask(copy[a], copy[c], v);
      const yNew = copy.length;
      copy.push({ pos: r1.pos, neg: r1.neg, p1: r1.sw ? c : a, p2: r1.sw ? a : c, v });
      copy[w] = { ...copy[w], p1: yNew, p2: b, v: u };
    } else {
      const r1 = resolveMask(copy[b], copy[c], v);
      const yNew = copy.length;
      copy.push({ pos: r1.pos, neg: r1.neg, p1: r1.sw ? c : b, p2: r1.sw ? b : c, v });
      copy[w] = { ...copy[w], p1: a, p2: yNew, v: u };
    }
  } else if (mv.type === 'swap2') {
    const r1 = resolveMask(copy[a], copy[c], v);
    const r2 = resolveMask(copy[b], copy[c], v);
    const y1 = copy.length;
    copy.push({ pos: r1.pos, neg: r1.neg, p1: r1.sw ? c : a, p2: r1.sw ? a : c, v });
    const y2 = copy.length;
    copy.push({ pos: r2.pos, neg: r2.neg, p1: r2.sw ? c : b, p2: r2.sw ? b : c, v });
    copy[w] = { ...copy[w], p1: y1, p2: y2, v: u };
  }
  return cleanAndVerify(php, copy, nodes.length - 1);
}

// Rewire pass: try replacing any node w with res(i, j, v) for any existing earlier i, j that gives a subset of w!
function rewirePass(php, nodes) {
  let improved = true;
  while (improved) {
    improved = false;
    // Compute out-degrees to prioritize nodes whose parents have out-degree 1
    const outdeg = new Int32Array(nodes.length);
    for (const nd of nodes) if (nd.p1 !== -1) { outdeg[nd.p1]++; outdeg[nd.p2]++; }

    for (let w = nodes.length - 1; w >= 0; w--) {
      const nw = nodes[w];
      if (nw.p1 === -1) continue;
      if (outdeg[nw.p1] > 1 && outdeg[nw.p2] > 1) continue; // replacing w's parents won't kill either parent directly
      // Check if any two earlier nodes i, j resolve to a subset of nw
      let found = null;
      for (let i = 0; i < w && !found; i++) {
        if (i === nw.p1 && outdeg[i] === 1) continue;
        if (i === nw.p2 && outdeg[i] === 1) continue;
        const ni = nodes[i];
        // ni's pos \ nw.pos must be at most 1 bit (the pivot!)
        const extraPos = ni.pos & ~nw.pos;
        const extraNeg = ni.neg & ~nw.neg;
        if (extraPos !== 0 && extraNeg !== 0) continue;
        if (extraPos !== 0 && (extraPos & (extraPos - 1)) !== 0) continue;
        if (extraNeg !== 0 && (extraNeg & (extraNeg - 1)) !== 0) continue;
        if (extraPos === 0 && extraNeg === 0) {
          // ni already subsumes nw!
          found = { sub: i };
          break;
        }
        const pivotBit = extraPos || extraNeg;
        const v = 31 - Math.clz32(pivotBit);
        const iIsPos = extraPos !== 0;
        for (let j = 0; j < w; j++) {
          if (j === i) continue;
          if (j === nw.p1 && outdeg[j] === 1) continue;
          if (j === nw.p2 && outdeg[j] === 1) continue;
          const nj = nodes[j];
          if (iIsPos) {
            if (!(nj.neg & pivotBit)) continue;
            if ((nj.pos & ~nw.pos) !== 0) continue;
            if (((nj.neg & ~pivotBit) & ~nw.neg) !== 0) continue;
            found = { p1: i, p2: j, v };
            break;
          } else {
            if (!(nj.pos & pivotBit)) continue;
            if ((nj.neg & ~nw.neg) !== 0) continue;
            if (((nj.pos & ~pivotBit) & ~nw.pos) !== 0) continue;
            found = { p1: j, p2: i, v };
            break;
          }
        }
      }
      if (found) {
        const copy = nodes.map(nd => ({ ...nd }));
        if (found.sub !== undefined) {
          for (const nd of copy) {
            if (nd.p1 === w) nd.p1 = found.sub;
            if (nd.p2 === w) nd.p2 = found.sub;
          }
        } else {
          copy[w] = { ...copy[w], p1: found.p1, p2: found.p2, v: found.v };
        }
        const cand = cleanAndVerify(php, copy, nodes.length - 1);
        if (cand && cand.length < nodes.length) {
          nodes = cand;
          improved = true;
          break;
        }
      }
    }
  }
  return nodes;
}

function makeRng(seed) {
  let s = seed >>> 0;
  return () => {
    s ^= s << 13; s >>>= 0;
    s ^= s >>> 17; s >>>= 0;
    s ^= s << 5; s >>>= 0;
    return (s >>> 0) / 4294967296;
  };
}

function optimizeSA(m, n, iters, seed) {
  const { php, nodes: initNodes } = buildBussTuran(m, n);
  let cur = initNodes;
  let best = initNodes;
  const rng = makeRng(seed);

  let temp = 2.0;
  const cooling = Math.pow(0.05 / 2.0, 1 / iters);

  for (let it = 0; it < iters; it++) {
    const moves = generateMoves(cur);
    if (moves.length === 0) break;

    let mv;
    if (rng() < 0.4) {
      const good = moves.filter(x => x.exists);
      mv = good.length > 0 ? good[Math.floor(rng() * good.length)] : moves[Math.floor(rng() * moves.length)];
    } else {
      mv = moves[Math.floor(rng() * moves.length)];
    }

    const next = applyMove(php, cur, mv);
    if (!next) continue;
    // Cap drift so DAG doesn't explode
    if (next.length > best.length + 12) continue;

    const delta = next.length - cur.length;
    if (delta <= 0 || rng() < Math.exp(-delta / temp)) {
      cur = next;
      if (it % 50 === 0) cur = rewirePass(php, cur);
      if (cur.length < best.length) {
        cur = rewirePass(php, cur);
        strictVerify(php, cur);
        best = cur;
        console.log(`  [PHP(${m},${n}) seed=${seed} it=${it}] NEW BEST: ${best.length} (res=${best.length - php.axioms.length})`);
      }
    }
    temp *= cooling;
  }
  return best;
}

console.log('=== Testing Unrestricted SA Pivot-Swap Optimization ===');
for (const [m, n, iters, seeds] of [[3, 2, 5000, 3], [4, 3, 15000, 5], [5, 4, 25000, 5]]) {
  let globalBest = Infinity;
  for (let s = 1; s <= seeds; s++) {
    const b = optimizeSA(m, n, iters, s * 2027);
    if (b.length < globalBest) globalBest = b.length;
  }
  console.log(`>>> PHP(${m},${n}) GLOBAL BEST = ${globalBest}`);
}
