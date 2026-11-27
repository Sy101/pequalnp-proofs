// Print the 17-line PURE-TREE (ZERO REUSE!) Res(2) refutation of PHP(3,2)!!
const NUM_P = 3, NUM_H = 2, NUM_V = 6, NUM_L = 12;
const lit = (p, h, s) => (p * NUM_H + h) * 2 + s;
const names = ['x00','x01','x10','x11','x20','x21'];

const termLits = [];
const termPair = new Int32Array(NUM_L * NUM_L).fill(-1);
for (let l = 0; l < NUM_L; l++) { termLits.push([l]); termPair[l*NUM_L+l] = l; }
for (let a = 0; a < NUM_L; a++) for (let b = a+1; b < NUM_L; b++) {
  if ((a ^ 1) === b) continue;
  const id = termLits.length;
  termLits.push([a, b]);
  termPair[a*NUM_L+b] = id;
  termPair[b*NUM_L+a] = id;
}

const cL = a => [...new Set(a)].sort((x,y) => x - y);
const kL = a => a.join('.');
const sL = L => L.length === 0 ? 'EMPTY' :
  L.map(t => termLits[t].map(l => (l&1?'':'~')+names[l>>1]).join('&')).join(' | ');

const axioms = [
  cL([lit(0,0,1), lit(0,1,1)]), // 0: P0
  cL([lit(1,0,1), lit(1,1,1)]), // 1: P1
  cL([lit(2,0,1), lit(2,1,1)]), // 2: P2
  cL([lit(0,0,0), lit(1,0,0)]), // 3: H01_0
  cL([lit(0,0,0), lit(2,0,0)]), // 4: H02_0
  cL([lit(1,0,0), lit(2,0,0)]), // 5: H12_0
  cL([lit(0,1,0), lit(1,1,0)]), // 6: H01_1
  cL([lit(0,1,0), lit(2,1,0)]), // 7: H02_1
  cL([lit(1,1,0), lit(2,1,0)]), // 8: H12_1
];

const allOnes = (1n << 64n) - 1n;
const tSat = termLits.map(lits => {
  let m = 0n;
  for (let a = 0; a < 64; a++) {
    let ok = true;
    for (const l of lits) if (((a >> (l >> 1)) & 1) !== (l & 1)) { ok = false; break; }
    if (ok) m |= (1n << BigInt(a));
  }
  return m;
});
const isTaut = L => { let m = 0n; for (const t of L) m |= tSat[t]; return m === allOnes; };

function allBinaryOps(A, B) {
  const out = [];
  for (const t of A) {
    const negs = termLits[t].map(x => x ^ 1);
    if (negs.every(nt => B.includes(nt))) {
      const r = cL([...A.filter(x => x !== t), ...B.filter(x => !negs.includes(x))]);
      if (!isTaut(r)) out.push({ line: r, rule: 'cut', t });
    }
  }
  for (const t of B) {
    const negs = termLits[t].map(x => x ^ 1);
    if (negs.every(nt => A.includes(nt))) {
      const r = cL([...B.filter(x => x !== t), ...A.filter(x => !negs.includes(x))]);
      if (!isTaut(r)) out.push({ line: r, rule: 'cutR', t });
    }
  }
  for (const t1 of A) for (const t2 of B) {
    const m = [...new Set([...termLits[t1], ...termLits[t2]])].sort((a,b) => a - b);
    if (m.length > 2) continue;
    if (m.length === 2 && (m[0] ^ 1) === m[1]) continue;
    const u = m.length === 1 ? m[0] : termPair[m[0] * NUM_L + m[1]];
    const r = cL([...A.filter(x => x !== t1), ...B.filter(x => x !== t2), u]);
    if (!isTaut(r)) out.push({ line: r, rule: 'andI', t1, t2 });
  }
  const seen = new Set();
  return out.filter(x => { const k = kL(x.line); if (seen.has(k)) return false; seen.add(k); return true; });
}

const treeLines = Array.from({ length: 512 }, () => new Map());
for (let i = 0; i < 9; i++) treeLines[1 << i].set(kL(axioms[i]), { line: axioms[i], ax: i });
const masksBySize = Array.from({ length: 10 }, () => []);
for (let m = 1; m < 512; m++) {
  let c = 0, x = m; while (x) { x &= x - 1; c++; }
  masksBySize[c].push(m);
}

for (let sz = 2; sz <= 9; sz++) {
  const maxT = sz <= 4 ? 4 : (sz <= 6 ? 3 : (sz <= 8 ? 2 : 0));
  for (const m of masksBySize[sz]) {
    const map = treeLines[m];
    for (let sub = (m - 1) & m; sub > 0; sub = (sub - 1) & m) {
      const oth = m ^ sub;
      if (sub > oth) continue;
      for (const [k1, a] of treeLines[sub]) for (const [k2, b] of treeLines[oth]) {
        for (const op of allBinaryOps(a.line, b.line)) {
          if (op.line.length <= maxT) {
            const k = kL(op.line);
            if (!map.has(k)) map.set(k, { line: op.line, rule: op.rule, sub, k1, oth, k2 });
          }
        }
      }
    }
  }
}

function dump(m, k, indent = '') {
  const node = treeLines[m].get(k);
  if (node.ax !== undefined) {
    console.log(`${indent}[ax${node.ax}] ${sL(node.line)}`);
    return;
  }
  console.log(`${indent}[${node.rule}] ${sL(node.line)}`);
  dump(node.sub, node.k1, indent + '  ');
  dump(node.oth, node.k2, indent + '  ');
}
console.log('=== 17-LINE PURE-TREE RES(2) REFUTATION OF PHP(3,2) ===');
dump(511, '');
