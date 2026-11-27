'use strict';

// 1. Unit-test Subcase B of solve_case4_exact.js on a GENUINELY NON-READ-ONCE M (using Th2(3)!)
// 2. Check if A = 32435687 has a size-10 general circuit (or if even size 10 is impossible?!).
//    Wait: check ALL ways to get size 10:
//    - We know !A in 9 monotone gates -> A in 10 gates! Let's check !A <= 9 monotone gates EXHAUSTIVELY using live-set search!
//    - Also check u=2, b=8, |supp|=9 (read-once on 9 vars with 2 NOTs -> size 10) for dr=0 or dc=4!

const MASK = (1 << 25) - 1;
const TARGET = 32435687;
const NOT_TARGET = (~TARGET) & MASK;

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

// 1. Genuine non-read-once M unit test for Subcase B:
// Let vars = [1, 2, 3, 4, 5, 6, 7, 8] (r1..r4, c0..c3).
// Take M on 6 inputs {r2, r3, r4, c0, c1, c2} = ((r2|c0) & r3) | (r2 & c0) | (r4 & c1 & c2)?
// Wait: on oneEach, r2 & r3 = 0! So use r2, r3, c0, c1!
// Let x = r2 | c2 (1 bin), y = r3 | c1 (1 bin), z = r4 | c0 (1 bin).
// Now (x & y) | (z & (x | y)) has excess 2 (x, y both used twice).
// For excess 1 on 6 vars, let w = r2 | c2 (1 bin), and use w TWICE:
//   M = ((w & c0) | r3) & (w | (c1 & r4)) -- wait on oneEach, r3 & r4 = 0, c0 & c1 = 0, let's check if it's read-once!
// Better: pick 3 vars where NO two are disjoint: e.g. x = r2 | r3, y = c0 | c1, z = r2 | c2 (wait r2 reused -> excess 1!)
// Let's just search for a genuine excess-1 function on 6 vars that is NOT in ro0[63]!
{
  const vars = [1, 2, 3, 4, 5, 6, 7, 8];
  const N = 256;
  const ro0 = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < 8; i++) ro0[1 << i].add(INPUTS[vars[i]]);
  for (let m = 1; m < N; m++) {
    if ((m & (m - 1)) === 0) continue;
    for (let s = (m - 1) & m; s > 0; s = (s - 1) & m) {
      const o = m ^ s; if (s > o) continue;
      for (const a of ro0[s]) for (const b of ro0[o]) { ro0[m].add(a & b); ro0[m].add(a | b); }
    }
  }
  // Find an excess-1 M on SM = 0b01111110 (bits 1..6: r2,r3,r4,c0,c1,c2) NOT in ro0[SM]!
  const SM = 0b01111110;
  let M_nonro = null;
  for (let T = SM; T > 0 && !M_nonro; T = (T - 1) & SM) {
    const otherVars = [];
    for (let i = 0; i < 8; i++) if (((SM >> i) & 1) && !((T >> i) & 1)) otherVars.push(INPUTS[vars[i]]);
    for (const wv of ro0[T]) {
      const leaves = [...otherVars, wv, wv];
      const k = leaves.length, M2 = 1 << k;
      const dp = Array.from({ length: M2 }, () => new Set());
      for (let i = 0; i < k; i++) dp[1 << i].add(leaves[i]);
      for (let m = 1; m < M2; m++) {
        if ((m & (m - 1)) === 0) continue;
        for (let s = (m - 1) & m; s > 0; s = (s - 1) & m) {
          const o = m ^ s; if (s > o) continue;
          for (const a of dp[s]) for (const b of dp[o]) { dp[m].add(a & b); dp[m].add(a | b); }
        }
      }
      for (const M of dp[M2 - 1]) {
        if (!ro0[SM].has(M)) { M_nonro = M; break; }
      }
      if (M_nonro) break;
    }
  }
  console.log('Found genuinely non-read-once M on 6 vars:', M_nonro !== null, M_nonro);
  // Build target = ((~M_nonro) | r1) & c3 (which is 8 bin + 1 NOT = 9 gates, strictly Subcase B!)
  const tgt = (((~M_nonro) & MASK) | INPUTS[1]) & INPUTS[8];
  // Verify solve_case4_exact's Subcase B finds it!
  const rest = [INPUTS[1], INPUTS[8]];
  // getTargetConstraintsForG:
  const k = 3, M3 = 8;
  const dp = Array.from({ length: M3 }, () => new Set());
  dp[1].add((BigInt(rest[0]) << 25n) | BigInt(rest[0]));
  dp[2].add((BigInt(rest[1]) << 25n) | BigInt(rest[1]));
  dp[4].add(BigInt(MASK));
  for (let m = 1; m < M3; m++) {
    if ((m & (m - 1)) === 0) continue;
    for (let s = (m - 1) & m; s > 0; s = (s - 1) & m) {
      const o = m ^ s; if (s > o) continue;
      for (const p1 of dp[s]) {
        const a1 = Number(p1 >> 25n), b1 = Number(p1 & 0x1ffffffn);
        for (const p2 of dp[o]) {
          const a2 = Number(p2 >> 25n), b2 = Number(p2 & 0x1ffffffn);
          dp[m].add((BigInt(a1 & a2) << 25n) | BigInt(b1 & b2));
          dp[m].add((BigInt(a1 | a2) << 25n) | BigInt(b1 | b2));
        }
      }
    }
  }
  const constraints = [];
  for (const p of dp[7]) {
    const A = Number(p >> 25n), B = Number(p & 0x1ffffffn);
    if ((A & ~tgt) !== 0 || (tgt & ~B) !== 0) continue;
    const care = B & (~A) & MASK;
    constraints.push([care & tgt, care & (~tgt) & MASK]);
  }
  let hit = false;
  for (const [q0, q1] of constraints) if ((M_nonro & q0) === 0 && (M_nonro & q1) === q1) hit = true;
  console.log('Subcase B detects genuine non-read-once M:', hit);
}

// 2. Exact live-set search: Can !A (6 ones, 19 zeros) be computed in <= 9 monotone gates (giving size 10 for A)?!
// Wait: !A has 6 ones: (0,3),(0,4),(1,4),(2,2),(3,1),(4,0), and 19 zeros!
// Note: in !A, EVERY input wire has at least one 1 (r0:{(0,3),(0,4)}, r1:{(1,4)}, r2:{(2,2)}, r3:{(3,1)}, r4:{(4,0)},
// c0:{(4,0)}, c1:{(3,1)}, c2:{(2,2)}, c3:{(0,3)}, c4:{(0,4),(1,4)}).
// And ALL 10 inputs are required for !A (since no row or col of !A is all-0s, wait: every row has a 1 and every col has a 1,
// and dropping any input leaves a 1 uncovered or unseparated from a 0!).
// So in <= 9 monotone gates on 10 inputs, `extra = 9 + 1 - 10 = 0`!!
// WAIT A SECOND!!
// `extra = 0` means ANY <= 9-gate monotone circuit for !A MUST BE A READ-ONCE MONOTONE TREE ON 10 INPUTS!!
// AND WE ALREADY CHECKED READ-ONCE ON 10 INPUTS WITH 1 NOT (which INCLUDES `NOT(read-once monotone on 10 inputs)`) = FALSE!!
console.log('\nNote: !A in <= 9 monotone gates has extra = 9 + 1 - 10 = 0 (read-once on 10 inputs) => ALREADY PROVED IMPOSSIBLE by Audit 3!');

// 3. Check if A has a size-10 general circuit with u=2, b=8, |supp|=9 (read-once on 9 inputs with 2 NOTs)!
console.log('\n=== Checking size 10 (u=2, b=8, |supp|=9) for A ===');
function checkRO(vars, maxNots) {
  const k = vars.length, N = 1 << k;
  const dp = Array.from({ length: N }, () => Array.from({ length: maxNots + 1 }, () => new Set()));
  for (let i = 0; i < k; i++) {
    const v = INPUTS[vars[i]];
    dp[1 << i][0].add(v);
    dp[1 << i][1].add((~v) & MASK);
  }
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub; if (sub > other) continue;
      for (let c1 = 0; c1 <= maxNots; c1++) {
        for (let c2 = 0; c1 + c2 <= maxNots; c2++) {
          const dst = dp[mask][c1 + c2];
          for (const v1 of dp[sub][c1]) for (const v2 of dp[other][c2]) { dst.add(v1 & v2); dst.add(v1 | v2); }
        }
      }
    }
    for (let c = 0; c < maxNots; c++) {
      const dst = dp[mask][c + 1];
      for (const v of dp[mask][c]) dst.add((~v) & MASK);
    }
  }
  for (let c = 0; c <= maxNots; c++) if (dp[N - 1][c].has(TARGET)) return c;
  return -1;
}
// Check drop r0 (same as drop c4 by symmetry) and drop r1 (same as drop c3) and drop r2!
for (const drop of [0, 1, 2]) {
  const vars = [];
  for (let i = 0; i < 10; i++) if (i !== drop) vars.push(i);
  const t0 = Date.now();
  const c = checkRO(vars, 2);
  console.log(`  drop w${drop} (9 vars, <=2 NOTs, size <=10): result=${c} (${Date.now() - t0}ms)`);
}
