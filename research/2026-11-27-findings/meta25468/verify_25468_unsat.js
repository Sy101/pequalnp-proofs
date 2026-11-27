'use strict';

// 1. Independent sanity check of our Case 4 exhaustive proof for L-meta-25468!
//    Test that our exact Case 4 algorithm FINDS synthetic 9-gate circuits (b=8, u=1, |supp|=8)
//    in ALL 5 structural locations of the unique outdeg-2 node `w`:
//      Loc 1 (Subcase B): both uses of w are inside M (M has excess 1, above g=~M is read-once)
//      Loc 2a (Subcase A): w = g = ~M used twice above
//      Loc 2b (Subcase A): w = M used once in g=~M and once positively above
//      Loc 3 (Subcase A): w is strictly inside M (read-once) and used once above g
//      Loc 4 (Subcase A): both uses of w are outside M (above g)
// 2. Also explicitly check |SM| <= 2 in Subcase B for A = 32435687 across all 25 (dr, dc) (closing the line 191 skip!).
// 3. Also check if A = 32435687 has a size-10 general circuit (e.g. via exact check of u=1, b=9, |supp|=10 or similar)!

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

// First: verify |SM| <= 2 in Subcase B for A = 32435687 across all 25 (dr, dc):
// In fact, can ANY function M depending on <= 2 of the 8 inputs satisfy (M & req0) === 0 && (M & req1) === req1?
console.log('=== AUDIT 1: Can ANY function on <= 2 inputs satisfy req0/req1 for ANY (dr, dc)? ===');
{
  let anyPossible = false;
  for (let dr = 0; dr < 5; dr++) {
    for (let dc = 0; dc < 5; dc++) {
      const vars = [];
      for (let i = 0; i < 5; i++) if (i !== dr) vars.push(i);
      for (let j = 0; j < 5; j++) if (j !== dc) vars.push(5 + j);
      let req0 = 0, req1 = 0;
      for (let p = 0; p < 25; p++) {
        if (!((TARGET >>> p) & 1)) continue;
        let vp = 0;
        for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> p) & 1) vp |= 1 << k;
        for (let q = 0; q < 25; q++) {
          if ((TARGET >>> q) & 1) continue;
          let vq = 0;
          for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> q) & 1) vq |= 1 << k;
          if ((vp & vq) === vp) { req0 |= 1 << p; req1 |= 1 << q; }
        }
      }
      // Check all pairs of variables (i, j) from vars: can ANY boolean function of (vars[i], vars[j]) separate req0 from req1?
      for (let i = 0; i < 8; i++) {
        for (let j = i; j < 8; j++) {
          // 4 possible input patterns of (vi, vj)
          let seen0 = 0, seen1 = 0;
          for (let p = 0; p < 25; p++) {
            const pat = (((INPUTS[vars[i]] >>> p) & 1) << 1) | ((INPUTS[vars[j]] >>> p) & 1);
            if ((req0 >>> p) & 1) seen0 |= 1 << pat;
            if ((req1 >>> p) & 1) seen1 |= 1 << pat;
          }
          if ((seen0 & seen1) === 0) {
            console.log(`  POSSIBLE! dr=${dr} dc=${dc} i=${i} j=${j}`);
            anyPossible = true;
          }
        }
      }
    }
  }
  console.log('Audit 1 (|SM| <= 2 ever possible?):', anyPossible);
}

// Audit 2: Sanity-test our Case 4 solver logic on synthetic 9-gate circuits (b=8, u=1, |supp|=8)
// for all 5 locations of w!
function canReadOnceMono(leaves, target) {
  const k = leaves.length;
  const N = 1 << k;
  const dp = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < k; i++) dp[1 << i].add(leaves[i]);
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const dst = dp[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const a of dp[sub]) for (const b of dp[other]) { dst.add(a & b); dst.add(a | b); }
    }
  }
  return dp[N - 1].has(target);
}

function canExcess1Mono(leaves, target) {
  const k = leaves.length;
  const N = 1 << k;
  const ro = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < k; i++) ro[1 << i].add(leaves[i]);
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const dst = ro[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const a of ro[sub]) for (const b of ro[other]) { dst.add(a & b); dst.add(a | b); }
    }
  }
  if (ro[N - 1].has(target)) return true;
  for (let T = 1; T < N; T++) {
    const rest = [];
    for (let i = 0; i < k; i++) if (!((T >> i) & 1)) rest.push(leaves[i]);
    for (const w of ro[T]) if (canReadOnceMono([...rest, w, w], target)) return true;
  }
  return false;
}

function getTargetConstraintsForG(rest, target) {
  const r = rest.length, k = r + 1, N = 1 << k;
  const dp = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < r; i++) { const v = BigInt(rest[i]); dp[1 << i].add((v << 25n) | v); }
  dp[1 << r].add(BigInt(MASK));
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const dst = dp[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const p1 of dp[sub]) {
        const a1 = Number(p1 >> 25n), b1 = Number(p1 & 0x1ffffffn);
        for (const p2 of dp[other]) {
          const a2 = Number(p2 >> 25n), b2 = Number(p2 & 0x1ffffffn);
          dst.add((BigInt(a1 & a2) << 25n) | BigInt(b1 & b2));
          dst.add((BigInt(a1 | a2) << 25n) | BigInt(b1 | b2));
        }
      }
    }
  }
  const constraints = [];
  const seen = new Set();
  for (const p of dp[N - 1]) {
    const A = Number(p >> 25n), B = Number(p & 0x1ffffffn);
    if ((A & ~target) !== 0 || (target & ~B) !== 0) continue;
    const care = B & (~A) & MASK;
    const r0 = care & target, r1 = care & (~target) & MASK;
    const key = `${r0},${r1}`;
    if (!seen.has(key)) { seen.add(key); constraints.push([r0, r1]); }
  }
  return constraints;
}

function testCase4OnTarget(vars, target) {
  let req0 = 0, req1 = 0;
  for (let p = 0; p < 25; p++) {
    if (!((target >>> p) & 1)) continue;
    let vp = 0;
    for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> p) & 1) vp |= 1 << k;
    for (let q = 0; q < 25; q++) {
      if ((target >>> q) & 1) continue;
      let vq = 0;
      for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> q) & 1) vq |= 1 << k;
      if ((vp & vq) === vp) { req0 |= 1 << p; req1 |= 1 << q; }
    }
  }
  if ((req0 & req1) !== 0) return 'conflict';
  const N = 1 << 8;
  const ro0 = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < 8; i++) ro0[1 << i].add(INPUTS[vars[i]]);
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const dst = ro0[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const a of ro0[sub]) for (const b of ro0[other]) { dst.add(a & b); dst.add(a | b); }
    }
  }
  // Subcase A
  for (let SM = 1; SM < N; SM++) {
    const rest = [];
    for (let i = 0; i < 8; i++) if (!((SM >> i) & 1)) rest.push(INPUTS[vars[i]]);
    for (const M of ro0[SM]) {
      if ((M & req0) !== 0 || (M & req1) !== req1) continue;
      const g = (~M) & MASK;
      if (canExcess1Mono([...rest, g], target)) return 'SubcaseA_loc24';
      for (let T = SM; T > 0; T = (T - 1) & SM) {
        for (const w of ro0[T]) {
          if (canReadOnceMono([...rest, g, w], target)) return 'SubcaseA_loc23';
        }
      }
    }
  }
  // Subcase B
  for (let SM = 1; SM < N; SM++) {
    const rest = [];
    for (let i = 0; i < 8; i++) if (!((SM >> i) & 1)) rest.push(INPUTS[vars[i]]);
    if (rest.length > 5) continue;
    const constraints = getTargetConstraintsForG(rest, target);
    if (constraints.length === 0) continue;
    for (let T = SM; T > 0; T = (T - 1) & SM) {
      const otherVars = [];
      for (let i = 0; i < 8; i++) if (((SM >> i) & 1) && !((T >> i) & 1)) otherVars.push(INPUTS[vars[i]]);
      for (const w of ro0[T]) {
        const leaves = [...otherVars, w, w];
        const k = leaves.length, M2 = 1 << k;
        const dp = Array.from({ length: M2 }, () => new Set());
        for (let i = 0; i < k; i++) dp[1 << i].add(leaves[i]);
        for (let mask = 1; mask < M2; mask++) {
          if ((mask & (mask - 1)) === 0) continue;
          const dst = dp[mask];
          for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
            const other = mask ^ sub;
            if (sub > other) continue;
            for (const a of dp[sub]) for (const b of dp[other]) { dst.add(a & b); dst.add(a | b); }
          }
        }
        for (const M of dp[M2 - 1]) {
          for (const [r0, r1] of constraints) {
            if ((M & r0) === 0 && (M & r1) === r1) return 'SubcaseB_loc1';
          }
        }
      }
    }
  }
  return 'NOT_FOUND';
}

console.log('\n=== AUDIT 2: Synthetic positive tests of all 5 Case-4 locations ===');
const v = [1, 2, 3, 4, 5, 6, 7, 8]; // drop r0, c4
const [a, b, c, d, e, f, h, p] = v.map(i => INPUTS[i]);
// Loc 1 (w inside M, used twice inside M):
// w = a|e (1), M = ((w&b)|(w&f)) | (c&h) (4+1=5 -> total 6 bin), g = ~M (1 NOT), out = (g|d)&p (2 bin) -> 8 bin + 1 NOT!
const t_loc1 = ((~(((a | e) & b) | ((a | e) & f) | (c & h))) & MASK | d) & p;
// Loc 2a (w = g used twice above):
// M = (a&e)|(b&f)|(c&h) (5 bin), g = ~M (1 NOT), out = (g&d) | (g&p) (3 bin) -> 8 bin + 1 NOT!
const g2a = (~((a & e) | (b & f) | (c & h))) & MASK;
const t_loc2a = (g2a & d) | (g2a & p);
// Loc 2b (w = M used positively above AND in ~M):
const M2b = (a & e) | (b & f) | (c & h);
const t_loc2b = ((~M2b & MASK) & d) | (M2b & p);
// Loc 3 (w inside M, used once in M and once above):
const w3 = a | e;
const M3 = (w3 & f) | (b & h) | (c & p); // 5 bin + 1 for w3 = 6 bin
const t_loc3 = ((~M3 & MASK) & d) | w3; // 2 bin -> 8 bin + 1 NOT!
// Loc 4 (w outside M, used twice above):
const M4 = (a & e) | (b & f); // 3 bin
const g4 = (~M4) & MASK;
const w4 = c | h; // 1 bin
const t_loc4 = ((g4 & w4) | d) & (w4 | p); // 4 bin -> 8 bin + 1 NOT!

for (const [name, tgt] of [['loc1', t_loc1], ['loc2a', t_loc2a], ['loc2b', t_loc2b], ['loc3', t_loc3], ['loc4', t_loc4]]) {
  console.log(`  Synthetic ${name}:`, testCase4OnTarget(v, tgt));
}

// AUDIT 3: Wait! Check if there is ANY Case 4 edge case where `w` is an INPUT wire used in BOTH M and above M,
// AND M is NOT read-once? No, excess is 1, so only ONE wire can have outdeg 2!
// WAIT A SECOND!! WHAT ABOUT A CIRCUIT WHERE `b = 8, u = 1, |supp| = 8` AND `M` USES A WIRE `w` THAT HAS `outdeg = 2`,
// WHERE ONE USE OF `w` IS IN `M`, ONE USE OF `w` IS ABOVE `g`, AND `T` (support of `w`) IS A SUBSET OF `SM`?
// Checked in `loc3`!!
// WAIT A SECOND!! WHAT IF `w` IS USED TWICE, AND **BOTH** USES ARE AT THE SAME GATE `w & w` or `w | w`? Trivial, reduces size!
// WAIT A SECOND!! WHAT IF `g = ~M` IS USED ONLY ONCE, AND THERE IS A SECOND NOT GATE? That's u = 2, already checked!
// WAIT A SECOND!! WHAT IF ONE OF THE 8 BINARY GATES IS `AND` OR `OR` OF **TWO COPIES OF THE SAME WIRE**, OR A **CONSTANT**? Reduces size!
console.log('\n=== AUDIT 3: Check if A = 32435687 has a size-10 general circuit (e.g. !A in 9 gates)! ===');
// Remember: 5x5 crown has !crown in 9 gates (5 ANDs + 4 ORs) -> crown in 10 gates!
// Can !A (6 ones: (0,3),(0,4),(1,4),(2,2),(3,1),(4,0)) be done in 9 monotone gates?
// Let's check with live-set search on !A (6 ones, 19 zeros)!!
// Wait: for !A, 6 ones:
//   (0,3), (0,4), (1,4), (2,2), (3,1), (4,0)
//   (r0 & (c3 | c4)) | (r1 & c4) | (r2 & c2) | (r3 & c1) | (r4 & c0) = 10 gates (so A in 11 gates)!
// Can we do !A in 9 monotone gates?!
//   Let's check:
//   - (0,3) has r0=1, c3=1
//   - (0,4) has r0=1, c4=1
//   - (1,4) has r1=1, c4=1
//   Notice {(0,3), (0,4), (1,4)} has NO 2x2 rectangle!
//   Wait: check if `((r0 | r1) & c4) | (r0 & c3)` = 4 gates, and we proved earlier that corner3 CANNOT be done in <= 3 gates (even with NOT!)!
//   Wait: what if we share a wire between corner3 and {(2,2),(3,1),(4,0)}? No, they are on DISJOINT rows and cols!
//   Wait: CAN `A` be done in 10 general gates (using NOT inside, not at the output)?!
//   Let's check `u = 1, b = 9, |supp| = 10` (read-once on 10 inputs with 1 NOT) quickly!
{
  const N = 1 << 10;
  const dp0 = Array.from({ length: N }, () => new Set());
  const dp1 = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < 10; i++) { dp0[1 << i].add(INPUTS[i]); dp1[1 << i].add((~INPUTS[i]) & MASK); }
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const d0 = dp0[mask], d1 = dp1[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const x of dp0[sub]) {
        for (const y of dp0[other]) { d0.add(x & y); d0.add(x | y); }
        for (const y of dp1[other]) { d1.add(x & y); d1.add(x | y); }
      }
      for (const x of dp1[sub]) {
        for (const y of dp0[other]) { d1.add(x & y); d1.add(x | y); }
      }
    }
    for (const x of d0) d1.add((~x) & MASK);
  }
  console.log('Read-once on 10 inputs with 1 NOT (size 10) achieves TARGET?', dp1[N - 1].has(TARGET));
}
