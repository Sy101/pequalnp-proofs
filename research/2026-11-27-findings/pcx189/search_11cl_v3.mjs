// Semantically-pruned depth closure (up to depth 7) + DAG search on the 8-var 11-clause subproblem!
// Target: <= 13 steps (which immediately gives <= 50 lines on PHP(4,3)!!).

const NUM_V = 8, NUM_L = 16;
const L = (v, s) => v * 2 + s;
const names = ['A1', 'A2', 'x20', 'x21', 'x22', 'x30', 'x31', 'x32'];

const termLits = [];
const termPair = new Int32Array(NUM_L * NUM_L).fill(-1);
for (let l = 0; l < NUM_L; l++) { termLits.push([l]); termPair[l * NUM_L + l] = l; }
for (let a = 4; a < NUM_L; a++) {
  for (let b = a + 1; b < NUM_L; b++) {
    if ((a ^ 1) === b) continue;
    const id = termLits.length;
    termLits.push([a, b]);
    termPair[a * NUM_L + b] = id;
    termPair[b * NUM_L + a] = id;
  }
}
const nB0 = termPair[L(2, 0) * NUM_L + L(5, 0)];
const nB1 = termPair[L(3, 0) * NUM_L + L(6, 0)];

const cL = a => [...new Set(a)].sort((x, y) => x - y);
const kL = a => a.join('.');
const sL = line => line.length === 0 ? 'EMPTY' :
  line.map(t => termLits[t].map(l => (l & 1 ? '' : '~') + names[l >> 1]).join('&')).join(' | ');

const axioms = [
  cL([nB0, L(0, 1)]),             // 0: ~B0 | A1
  cL([nB0, L(1, 1)]),             // 1: ~B0 | A2
  cL([L(0, 1), L(1, 1)]),         // 2: A1 | A2
  cL([L(0, 0), nB1]),             // 3: ~A1 | ~B1
  cL([L(2, 1), L(3, 1), L(4, 1)]),// 4: P2
  cL([L(5, 1), L(6, 1), L(7, 1)]),// 5: P3
  cL([L(2, 0), L(5, 0)]),         // 6: H23_0
  cL([L(3, 0), L(6, 0)]),         // 7: H23_1
  cL([L(4, 0), L(7, 0)]),         // 8: H23_2
  cL([L(1, 0), L(4, 0)]),         // 9: ~A2 | ~x22
  cL([L(1, 0), L(7, 0)]),         // 10: ~A2 | ~x32
];

const allOnes = (1n << 256n) - 1n;
const tSat = termLits.map(lits => {
  let m = 0n;
  for (let a = 0; a < 256; a++) {
    let ok = true;
    for (const l of lits) if (((a >> (l >> 1)) & 1) !== (l & 1)) { ok = false; break; }
    if (ok) m |= (1n << BigInt(a));
  }
  return m;
});
const lineSat = line => { let m = 0n; for (const t of line) m |= tSat[t]; return m; };
const isTaut = line => lineSat(line) === allOnes;
function popcnt(x) { let c = 0; while (x) { x &= x - 1n; c++; } return c; }

// Allow same-pigeon neg, same-hole neg, and same-hole pos 2-terms
const allowed2 = new Set();
for (let v1 = 2; v1 < 8; v1++) {
  for (let v2 = v1 + 1; v2 < 8; v2++) {
    const p1 = v1 < 5 ? 2 : 3, h1 = (v1 - 2) % 3;
    const p2 = v2 < 5 ? 2 : 3, h2 = (v2 - 2) % 3;
    if (p1 === p2 || h1 === h2) {
      allowed2.add(termPair[L(v1, 0) * NUM_L + L(v2, 0)]);
      if (h1 === h2) allowed2.add(termPair[L(v1, 1) * NUM_L + L(v2, 1)]);
    }
  }
}

function allOps(A, B) {
  const out = [];
  for (const t of A) {
    const negs = termLits[t].map(x => x ^ 1);
    if (negs.every(nt => B.includes(nt))) {
      const r = cL([...A.filter(x => x !== t), ...B.filter(x => !negs.includes(x))]);
      if (!isTaut(r)) out.push({ line: r, rule: 'cut' });
    }
  }
  for (const t of B) {
    const negs = termLits[t].map(x => x ^ 1);
    if (negs.every(nt => A.includes(nt))) {
      const r = cL([...B.filter(x => x !== t), ...A.filter(x => !negs.includes(x))]);
      if (!isTaut(r)) out.push({ line: r, rule: 'cutR' });
    }
  }
  for (const t1 of A) {
    if (t1 < 4 || t1 >= NUM_L) continue;
    for (const t2 of B) {
      if (t2 < 4 || t2 >= NUM_L || t1 === t2) continue;
      const u = termPair[t1 * NUM_L + t2];
      if (!allowed2.has(u)) continue;
      const r = cL([...A.filter(x => x !== t1), ...B.filter(x => x !== t2), u]);
      if (!isTaut(r)) out.push({ line: r, rule: 'andI' });
    }
  }
  const seen = new Set();
  return out.filter(x => { const k = kL(x.line); if (seen.has(k)) return false; seen.add(k); return true; });
}

// Keep ONLY lines of length <= 3 at depth >= 4 (except length 4 if pure singletons like B0|B1, which is already depth 2!)
// AND deduplicate / cap by semantic strength!
const byKey = new Map();
const lines = [];
function getId(L) {
  const k = kL(L);
  if (!byKey.has(k)) {
    const sat = lineSat(L);
    byKey.set(k, lines.length);
    lines.push({ line: L, key: k, sat, fals: 256 - popcnt(sat), depth: 99, parents: [] });
  }
  return byKey.get(k);
}
for (let i = 0; i < 11; i++) { lines[getId(axioms[i])].depth = 0; }

for (let d = 1; d <= 7; d++) {
  const maxLen = d <= 3 ? 4 : (d <= 5 ? 3 : 2);
  const curN = lines.length;
  const candMap = new Map();
  for (let i = 0; i < curN; i++) {
    for (let j = i + 1; j < curN; j++) {
      if (lines[i].depth !== d - 1 && lines[j].depth !== d - 1) continue;
      for (const op of allOps(lines[i].line, lines[j].line)) {
        if (op.line.length > maxLen) continue;
        // At depth >= 4, ignore lines with >= 2 positive 2-terms
        const k = kL(op.line);
        if (byKey.has(k)) {
          const id = byKey.get(k);
          if (lines[id].depth > 0 && lines[id].parents.length < 60 && !lines[id].parents.some(p => p[0]===i && p[1]===j)) {
            lines[id].parents.push([i, j, op.rule]);
          }
        } else {
          if (!candMap.has(k)) candMap.set(k, { line: op.line, parents: [[i, j, op.rule]] });
          else if (candMap.get(k).parents.length < 60) candMap.get(k).parents.push([i, j, op.rule]);
        }
      }
    }
  }
  // Keep top candidates by falsCount (strongest clauses!) + all len <= 2
  let cands = [...candMap.values()].map(c => ({ ...c, fals: 256 - popcnt(lineSat(c.line)) }));
  cands.sort((a, b) => (a.line.length - b.line.length) * 1000 + (b.fals - a.fals));
  const limit = d <= 3 ? 2000 : 1200;
  if (cands.length > limit) cands = cands.slice(0, limit);
  for (const c of cands) {
    const id = getId(c.line);
    lines[id].depth = d;
    lines[id].parents = c.parents;
  }
  console.log(`Depth ${d} (maxLen=${maxLen}): added ${cands.length}, total ${lines.length}, hasEmpty=${byKey.has('')}`);
}

const emptyId = byKey.get('');
if (emptyId !== undefined) {
  // Recompute minTree
  const minTree = new Int32Array(lines.length).fill(99);
  for (let i = 0; i < 11; i++) minTree[i] = 0;
  for (let pass = 0; pass < 20; pass++) {
    let ch = false;
    for (let id = 11; id < lines.length; id++) {
      for (const [i, j] of lines[id].parents) {
        const c = minTree[i] + minTree[j] + 1;
        if (c < minTree[id]) { minTree[id] = c; ch = true; }
      }
    }
    if (!ch) break;
  }
  console.log('emptyId:', emptyId, 'parents:', lines[emptyId].parents.length, 'minTree:', minTree[emptyId]);

  let best = 15, bestDag = null;
  for (let trial = 0; trial < 50000; trial++) {
    const chosen = new Map();
    const need = [emptyId];
    const inDag = new Set([emptyId]);
    let failed = false;
    while (need.length > 0) {
      if (chosen.size + need.length >= best) { failed = true; break; }
      const u = need.pop();
      if (u < 11 || chosen.has(u)) continue;
      const ps = lines[u].parents;
      if (ps.length === 0) { failed = true; break; }
      let bestSc = 1e9, pick = null;
      for (const p of ps) {
        const [i, j] = p;
        let cyc = false;
        if (chosen.has(i) || chosen.has(j)) {
          const vis = new Set([i, j]), st = [i, j];
          while (st.length) {
            const x = st.pop();
            if (x === u) { cyc = true; break; }
            const ch = chosen.get(x);
            if (ch) {
              if (!vis.has(ch[0])) { vis.add(ch[0]); st.push(ch[0]); }
              if (!vis.has(ch[1])) { vis.add(ch[1]); st.push(ch[1]); }
            }
          }
        }
        if (cyc) continue;
        const cI = (i < 11 || inDag.has(i)) ? 0 : minTree[i];
        const cJ = (j < 11 || inDag.has(j)) ? 0 : minTree[j];
        const addN = (i >= 11 && !inDag.has(i) ? 1 : 0) + (j >= 11 && !inDag.has(j) ? 1 : 0);
        const sc = cI + cJ + addN * 0.5 + Math.random() * (trial < 15000 ? 1.5 : 4.0);
        if (sc < bestSc) { bestSc = sc; pick = p; }
      }
      if (!pick) { failed = true; break; }
      chosen.set(u, pick);
      for (const x of [pick[0], pick[1]]) {
        if (x >= 11 && !inDag.has(x)) { inDag.add(x); need.push(x); }
      }
    }
    if (!failed && chosen.size < best) {
      best = chosen.size;
      bestDag = new Map(chosen);
      console.log(`*** Trial ${trial}: FOUND ${best}-STEP PROOF (TOTAL PHP43 = ${37 + best} LINES!!) ***`);
    }
  }
  if (bestDag) {
    console.log(`\nBest proof (${best} steps, total PHP43 = ${37 + best}):`);
    for (const [u, [i, j, r]] of bestDag) {
      console.log(`  [${r}] (${sL(lines[i].line)}) + (${sL(lines[j].line)}) -> ${sL(lines[u].line)}`);
    }
  }
}
