'use strict';

// Deep analysis and search for L-meta-25468:
// General (AND/OR/NOT, fan-in <= 2) circuit of size <= 9 representing A (32435687)
// First: let's check if a size <= 9 OR size 10 circuit exists!
// Wait: let's also check 6-wire / 7-wire / 8-wire reductions WITH NOT!
// Remember:
// 1. On 10 inputs, if we use [x0, r1, c3, x2, x3, x4] (4 OR gates), that leaves 5 gates (total 9) -> can we compute the 6-wire function in 5 gates WITH NOT?!
//    Wait: on 6 inputs, 5 binary gates is a TREE (0 NOTs)! Wait: NOT only reduces wires by 0, so with 6 wires you need >= 5 binary gates + any NOTs!
//    OH!! WAIT A SECOND!!
//    HOLD EVERYTHING!!
//    COUNT THE NUMBER OF INPUTS THAT MUST BE USED!!
//    Suppose a general circuit C has size <= 9!
//    Every binary gate (AND/OR) reduces the number of components by at most 1 (or increases support by at most 1).
//    Every unary NOT gate increases support by 0!
//    If C has `b` binary gates and `u` unary NOT gates (`b + u <= 9`),
//    then the output wire can depend on AT MOST `b + 1` input wires!!
//    WAIT A SECOND!!
//    HOW MANY INPUT WIRES MUST A CIRCUIT FOR `A` DEPEND ON?!
//    Let's check ALL subsets S of the 10 input wires {r0..r4, c0..c4}:
//    What is the MINIMUM number of input wires that determine A on oneEach u v?!
//    Obviously >= 8 (at least 4 of 5 rows, and at least 4 of 5 cols, because all 5 rows of A are distinct and all 5 cols of A are distinct!).
//    SO `b + 1 >= 8` => `b >= 7`!!
//    THEREFORE, IN ANY SIZE <= 9 CIRCUIT FOR A:
//      - `b >= 7`, so there are AT MOST **2** NOT gates (`u <= 2`)!!
//      - If `u = 2`: `b = 7`, support = **8** (EXACTLY 4 rows and 4 cols, and the 7 binary gates MUST form a **TREE** with fan-out 1 on EVERY wire, i.e., a **FORMULA** on 8 distinct inputs with 2 NOT gates inserted somewhere!!)
//      - If `u = 1`: `b <= 8`, support = **8 or 9**!
//        * If support = 9: the 8 binary gates MUST form a **TREE** (formula!) on 9 distinct inputs with 1 NOT gate!
//        * If support = 8: 8 binary gates + 1 NOT gate on 8 inputs (only ONE wire can have fan-out 2, OR one input read twice!)
//      - If `u = 0`: Monotone circuit of size <= 9 (impossible, monotone size >= 10, in fact >= 14 or 15!).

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

// WHOA!! STOP EVERYTHING!!
// WE CAN **EXHAUSTIVELY** CHECK ALL `u = 2, b = 7` (tree on 8 inputs + 2 NOTs)
// AND ALL `u = 1, b = 8, support = 9` (tree on 9 inputs + 1 NOT)
// IN LESS THAN ONE SECOND!!
// Wait: let's check BOTH right now!!
// Even better: in a tree (read-once formula!) on a set of variables V with <= k NOT gates:
// Using DP over subsets S of V (for |V| = 8, there are only 2^8 = 256 subsets! For |V| = 9, only 512 subsets!!):
// For each subset S and each number of NOTs c in {0, 1, 2}, we compute the EXACT set of 25-bit functions
// computable by a read-once tree on S using c NOT gates!!
// WAIT A SECOND!! THAT'S 100% EXACT AND COMPLETELY EXHAUSTIVE!!

function checkExactReadOnce(vars, maxNots, label) {
  const k = vars.length;
  const N = 1 << k;
  // dp[mask][nots] = Set of 25-bit ints
  const dp = Array.from({ length: N }, () =>
    Array.from({ length: maxNots + 1 }, () => new Map()) // val -> expr string
  );
  for (let i = 0; i < k; i++) {
    const m = 1 << i;
    const v = INPUTS[vars[i]];
    const nm = vars[i] < 5 ? `r${vars[i]}` : `c${vars[i] - 5}`;
    dp[m][0].set(v, nm);
    if (maxNots >= 1) dp[m][1].set((~v) & MASK, `~${nm}`);
  }
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue; // singletons done
    // Split mask into non-empty proper subsets sub and mask^sub (with sub < mask^sub)
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (let c1 = 0; c1 <= maxNots; c1++) {
        const m1 = dp[sub][c1];
        if (m1.size === 0) continue;
        for (let c2 = 0; c1 + c2 <= maxNots; c2++) {
          const m2 = dp[other][c2];
          if (m2.size === 0) continue;
          const dst = dp[mask][c1 + c2];
          for (const [v1, e1] of m1) {
            for (const [v2, e2] of m2) {
              const va = v1 & v2;
              if (!dst.has(va)) dst.set(va, `(${e1}&${e2})`);
              const vo = v1 | v2;
              if (!dst.has(vo)) dst.set(vo, `(${e1}|${e2})`);
            }
          }
        }
      }
    }
    // Apply NOT at root of mask
    for (let c = 0; c < maxNots; c++) {
      const src = dp[mask][c];
      const dst = dp[mask][c + 1];
      for (const [v, e] of src) {
        const nv = (~v) & MASK;
        if (!dst.has(nv)) dst.set(nv, `~${e}`);
      }
    }
  }
  const full = N - 1;
  for (let c = 0; c <= maxNots; c++) {
    if (dp[full][c].has(TARGET)) {
      console.log(`FOUND in ${label} with ${c} NOTs (size=${k - 1 + c}):`, dp[full][c].get(TARGET));
      return true;
    }
  }
  return false;
}

console.log('=== EXHAUSTIVE CHECK 1: All 8-input read-once formulas (7 bin + <=2 NOTs, size <= 9) ===');
let t0 = Date.now();
let foundAny = false;
for (let dropR = 0; dropR < 5; dropR++) {
  for (let dropC = 0; dropC < 5; dropC++) {
    const vars = [];
    for (let i = 0; i < 5; i++) if (i !== dropR) vars.push(i);
    for (let j = 0; j < 5; j++) if (j !== dropC) vars.push(5 + j);
    if (checkExactReadOnce(vars, 2, `drop r${dropR},c${dropC}`)) foundAny = true;
  }
}
console.log(`Check 1 done in ${Date.now() - t0}ms, foundAny=${foundAny}`);

console.log('\n=== EXHAUSTIVE CHECK 2: All 9-input read-once formulas (8 bin + <=1 NOT, size <= 9) ===');
t0 = Date.now();
foundAny = false;
for (let drop = 0; drop < 10; drop++) {
  const vars = [];
  for (let i = 0; i < 10; i++) if (i !== drop) vars.push(i);
  if (checkExactReadOnce(vars, 1, `drop w${drop}`)) foundAny = true;
}
console.log(`Check 2 done in ${Date.now() - t0}ms, foundAny=${foundAny}`);
