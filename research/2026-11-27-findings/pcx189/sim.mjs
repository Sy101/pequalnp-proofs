// Exact simulator and explorer for Res(2) on PHP(4,3)
// Variables: (p, h) where p in 0..3, h in 0..2 -> id = p*3 + h in 0..11
// Literal: (v, sign) -> int 0..23: v*2 + (sign ? 1 : 0). Negation is lit ^ 1.
// Term: sorted tuple of 1 or 2 lits (encoded as int or string).
// Note: In Lean, KTerm V = Finset (Literal V), KLine V = Finset (KTerm V).
// Term of size 0 (empty term) could theoretically exist in weak, wait:
// In PHP(4,3) axioms, every term has card 1.
// In andIntro: T1 union T2 has card <= 2 (so T1, T2 nonempty -> T1 union T2 nonempty).
// In andElim: T' nonempty.
// In cut: T nonempty.
// We encode any KTerm of size <= 2 canonically:
// size 0: "E"
// size 1: `${l}`
// size 2: `${Math.min(l1,l2)},${Math.max(l1,l2)}`
// Actually even faster: integer ID for terms!
// There are 24 size-1 terms (ids 0..23) and C(24,2)=276 size-2 terms (ids 24..299). Total 300 terms!

export const NUM_P = 4;
export const NUM_H = 3;
export const NUM_V = NUM_P * NUM_H; // 12
export const NUM_L = NUM_V * 2;     // 24

export function lit(p, h, sign) {
  return (p * NUM_H + h) * 2 + (sign ? 1 : 0);
}
export function neg(l) { return l ^ 1; }
export function litStr(l) {
  const v = l >> 1;
  const p = Math.floor(v / NUM_H);
  const h = v % NUM_H;
  return (l & 1 ? '' : '~') + `x${p}${h}`;
}

// Term table: termId -> sorted array of lits (length 1 or 2)
export const termLits = [];
export const term2Id = new Int32Array(NUM_L * NUM_L).fill(-1);
for (let l = 0; l < NUM_L; l++) {
  termLits.push([l]);
  term2Id[l * NUM_L + l] = l;
}
for (let a = 0; a < NUM_L; a++) {
  for (let b = a + 1; b < NUM_L; b++) {
    const id = termLits.length;
    termLits.push([a, b]);
    term2Id[a * NUM_L + b] = id;
    term2Id[b * NUM_L + a] = id;
  }
}
export const NUM_TERMS = termLits.length; // 300

export function makeTerm(lits) {
  const s = [...new Set(lits)].sort((a, b) => a - b);
  if (s.length === 1) return s[0];
  if (s.length === 2) return term2Id[s[0] * NUM_L + s[1]];
  return -1; // card > 2 or 0
}

export function termUnion(t1, t2) {
  const a = termLits[t1];
  const b = termLits[t2];
  const merged = [];
  for (const x of a) if (!merged.includes(x)) merged.push(x);
  for (const x of b) if (!merged.includes(x)) merged.push(x);
  if (merged.length > 2) return -1;
  return makeTerm(merged);
}

export function termStr(t) {
  return termLits[t].map(litStr).join('&');
}

// KLine: sorted unique array of termIds, with canonical string key
export function canonLine(terms) {
  const arr = [...new Set(terms)].sort((a, b) => a - b);
  return arr;
}
export function lineKey(line) {
  return line.join('.');
}
export function lineStr(line) {
  if (line.length === 0) return 'EMPTY';
  return line.map(termStr).join(' | ');
}

// PHP(4,3) axioms
export function phpAxioms() {
  const axs = [];
  // 4 pigeon clauses
  for (let p = 0; p < NUM_P; p++) {
    const ts = [];
    for (let h = 0; h < NUM_H; h++) ts.push(lit(p, h, true));
    axs.push(canonLine(ts));
  }
  // 18 hole clauses
  for (let h = 0; h < NUM_H; h++) {
    for (let p1 = 0; p1 < NUM_P; p1++) {
      for (let p2 = p1 + 1; p2 < NUM_P; p2++) {
        axs.push(canonLine([lit(p1, h, false), lit(p2, h, false)]));
      }
    }
  }
  return axs;
}

export function applyAndIntro(C, D, t1, t2) {
  if (!C.includes(t1) || !D.includes(t2)) return null;
  const u = termUnion(t1, t2);
  if (u === -1) return null;
  const res = [];
  for (const t of C) if (t !== t1) res.push(t);
  for (const t of D) if (t !== t2) res.push(t);
  res.push(u);
  return canonLine(res);
}

export function applyAndElim(C, t, subLit) {
  if (!C.includes(t)) return null;
  const lits = termLits[t];
  if (!lits.includes(subLit)) return null;
  const res = C.filter(x => x !== t);
  res.push(subLit);
  return canonLine(res);
}

export function applyCut(C, D, t) {
  if (!C.includes(t)) return null;
  const lits = termLits[t];
  const negTerms = lits.map(l => neg(l));
  for (const nt of negTerms) {
    if (!D.includes(nt)) return null;
  }
  const negSet = new Set(negTerms);
  const res = [];
  for (const x of C) if (x !== t) res.push(x);
  for (const x of D) if (!negSet.has(x)) res.push(x);
  return canonLine(res);
}

export function verifyProof(steps) {
  // steps: array of { rule: 'ax'|'weak'|'andIntro'|'andElim'|'cut', line, ... }
  const axSet = new Set(phpAxioms().map(lineKey));
  const lines = [];
  for (let i = 0; i < steps.length; i++) {
    const s = steps[i];
    const L = canonLine(s.line);
    if (s.rule === 'ax') {
      if (!axSet.has(lineKey(L))) throw new Error(`Step ${i}: not an axiom: ${lineStr(L)}`);
    } else if (s.rule === 'weak') {
      const C = lines[s.c];
      for (const t of C) if (!L.includes(t)) throw new Error(`Step ${i}: bad weak`);
    } else if (s.rule === 'andIntro') {
      const got = applyAndIntro(lines[s.c], lines[s.d], s.t1, s.t2);
      if (!got || lineKey(got) !== lineKey(L)) throw new Error(`Step ${i}: bad andIntro`);
    } else if (s.rule === 'andElim') {
      const got = applyAndElim(lines[s.c], s.t, s.sub);
      if (!got || lineKey(got) !== lineKey(L)) throw new Error(`Step ${i}: bad andElim`);
    } else if (s.rule === 'cut') {
      const got = applyCut(lines[s.c], lines[s.d], s.t);
      if (!got || lineKey(got) !== lineKey(L)) throw new Error(`Step ${i}: bad cut`);
    } else {
      throw new Error(`Step ${i}: unknown rule ${s.rule}`);
    }
    lines.push(L);
  }
  const hasEmpty = lines.some(L => L.length === 0);
  if (!hasEmpty) throw new Error('Proof does not derive empty line');
  return lines.length;
}
