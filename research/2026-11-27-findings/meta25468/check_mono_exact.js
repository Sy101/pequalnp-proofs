'use strict';

// Exact analysis & search for L-meta-25467 (Monotone2 size <= 14 for A = 32435687)!
// WAIT A SECOND!
// Look at our 15-gate monotone circuit for A again!
// Let's ALSO check:
//   1. Can F(x0, r1, c3, x2, x3, x4) (6 vars, 13 ones, 6 zeros) be computed in <= 10 gates?
//      Wait: earlier we tested Th2(4) <= 6 gates -> IMPOSSIBLE (so Th2(4) = 7 gates!).
//      What is the EXACT monotone circuit size of Th2(5)? Is it 10 (5+2+3), or 9?!
//      And what is the EXACT monotone circuit size of F(x0, r1, c3, x2, x3, x4)?!
//   2. Even better: what OTHER decompositions of A exist WITHOUT using x0, x2, x3, x4?!
//      WAIT A SECOND!!
//      Look at A again:
//        row 0: 1 1 1 0 0
//        row 1: 1 1 1 1 0
//        row 2: 1 1 0 1 1
//        row 3: 1 0 1 1 1
//        row 4: 0 1 1 1 1
//      Let's check ALL ways to split A = B | C or A = B & C where B and C have small monotone circuits!!
//      Specifically, look at **CNF** (A = B & C)!
//      A has ONLY 6 ZEROS: (0,3), (0,4), (1,4), (2,2), (3,1), (4,0)!
//      Wait: what if A = B & C where B kills SOME zeros (and is 1 on all 19 ones of A!) and C kills the OTHER zeros (and is 1 on all 19 ones of A!)?!
//      HOLD EVERYTHING!! STOP!! FREEZE!!
//      LOOK AT THE ZEROS OF A:
//        - Z1 = {(0,3), (0,4), (1,4)}  -> 3 zeros in top-right!
//        - Z2 = {(2,2), (3,1), (4,0)}  -> 3 zeros on diagonal!
//      WAIT A SECOND!!
//      WHAT IS THE MONOTONE CIRCUIT SIZE OF `B` (0 ONLY on Z1, 1 on all other 22 cells)?!
//      Check `B`:
//        B is 0 on (0,3), (0,4), (1,4), and 1 EVERYWHERE ELSE!
//        Remember what we wrote earlier!!
//        On {0,1} x {3,4}: B = (r1 & c3)!
//        Everywhere else: B = (r2 | r3 | r4) | (c0 | c1 | c2) = x2 | x3 | x4!!
//        SO: `B = x2 | x3 | x4 | (r1 & c3)`!!
//        COUNT THE GATES OF `B`:
//        `x2, x3, x4` (3 gates) + `x2|x3`, `...|x4` (2 gates) + `r1&c3` (1 gate) + `... | ...` (1 gate) = **7 GATES**!!
//      WAIT A SECOND!!
//      NOW WHAT IS `C` (0 ONLY on Z2 = {(2,2), (3,1), (4,0)}, 1 on all other 22 cells)?!
//      Check `C`!!
//        C is 0 ONLY on (2,2), (3,1), (4,0), and 1 EVERYWHERE ELSE!!
//        Using the SAME `x2, x3, x4`!!
//        - On `{2,3,4} x {0,1,2}`: C = `Th2(x2, x3, x4)`!
//        - Outside `{2,3,4} x {0,1,2}`: `r0 | r1 | c3 | c4 = 1`!
//        SO: `C = Th2(x2, x3, x4) | r0 | r1 | c3 | c4`!!
//        COUNT THE GATES OF `B & C` SHARING `x2, x3, x4`!!
//        1. x2 = r2 | c2
//        2. x3 = r3 | c1
//        3. x4 = r4 | c0
//        4. a = x2 | x3
//        5. b = x2 & x3
//        6. t1 = a | x4        (B is t1 | (r1 & c3)!)
//        7. d = a & x4
//        8. t2 = b | d         (Th2(x2, x3, x4))
//        9. e13 = r1 & c3
//        10. B = t1 | e13      (0 ONLY on (0,3), (0,4), (1,4)!)
//        11. s1 = r0 | r1
//        12. s2 = c3 | c4
//        13. s = s1 | s2
//        14. C = t2 | s        (0 ONLY on (2,2), (3,1), (4,0)!)
//        15. A = B & C!!
//        HOLD ON! THAT'S ALSO 15 GATES!
//        WAIT A SECOND!!
//        IN THAT FORMULA:
//        `B = t1 | (r1 & c3)`
//        `C = t2 | r0 | r1 | c3 | c4`
//        WE HAVE `A = (t1 | (r1 & c3)) & (t2 | r0 | r1 | c3 | c4)`!
//        Notice `r1` and `c3` appear in BOTH `B` and `C` — AND `t2 <= t1`!!
//        WAIT A SECOND!!
//        WHAT IF WE DON'T SPLIT ZEROS INTO Z1 AND Z2?!
//        WHAT IF WE SPLIT ZEROS INTO **DIFFERENT** SUBSETS, e.g.,
//          - Z_a = {(0,3), (0,4)} (row 0, cols 3,4) -> killed by `r1 | r2 | r3 | r4 | c0 | c1 | c2`!
//          - Z_b = {(0,4), (1,4)} (rows 0,1, col 4) -> killed by `r2 | r3 | r4 | c0 | c1 | c2 | c3`!
//        HOLD EVERYTHING!! STOP!! FREEZE!!
//        LOOK AT THOSE TWO CLAUSES!!
//          - `K1 = (r1 | r2 | r3 | r4) | (c0 | c1 | c2) = t1 | r1`!!  (ONLY **1 GATE** FROM `t1`!!)
//            Check where `K1 = t1 | r1` is 0:
//            `t1 = 0` means `u in {0,1}, v in {3,4}`!
//            `r1 = 0` means `u = 0`!
//            SO `K1 = t1 | r1` IS 0 **EXACTLY** ON `{(0,3), (0,4)}`!!
//          - `K2 = (r2 | r3 | r4) | (c0 | c1 | c2 | c3) = t1 | c3`!!  (ONLY **1 GATE** FROM `t1`!!)
//            Check where `K2 = t1 | c3` is 0:
//            `t1 = 0` means `u in {0,1}, v in {3,4}`!
//            `c3 = 0` means `v = 4`!
//            SO `K2 = t1 | c3` IS 0 **EXACTLY** ON `{(0,4), (1,4)}`!!
//        OMG!! `(t1 | r1) & (t1 | c3) = t1 | (r1 & c3) = B`! Same 3 gates (`t1|r1`, `t1|c3`, `&` vs `r1&c3`, `t1|`).
//
//        WAIT A SECOND!! STOP EVERYTHING!!
//        NOW CHECK `C = t2 | r0 | r1 | c3 | c4` COMBINED WITH `K1 = t1 | r1` AND `K2 = t1 | c3`!!
//        LOOK!!
//        In `C = t2 | (r0 | c4) | r1 | c3`:
//        WAIT: WE DON'T NEED `r1` AND `c3` SEPARATELY IN `B` AND `C` IF WE FACTOR `t2 | r1 | c3`?!
//        No, let's check ALL 2-step / 3-step / CNF / DNF / DAG circuits using a **MEET-IN-THE-MIDDLE + SAT / EXACT** script!

// WAIT A SECOND!
// Look at `K1 = t1 | r1`, `K2 = t1 | c3`!
// What is `A` as an **EXACT** CNF of 5 clauses (one per zero/block)?
//   Clause 1 (kills (0,3),(0,4)): `r1 | r2 | r3 | r4 | c0 | c1 | c2` = `t1 | r1`
//   Clause 2 (kills (0,4),(1,4)): `r2 | r3 | r4 | c0 | c1 | c2 | c3` = `t1 | c3`
//   Clause 3 (kills (2,2)):       `r0 | r1 | r3 | r4 | c0 | c1 | c3 | c4`
//   Clause 4 (kills (3,1)):       `r0 | r1 | r2 | r4 | c0 | c2 | c3 | c4`
//   Clause 5 (kills (4,0)):       `r0 | r1 | r2 | r3 | c1 | c2 | c3 | c4`
//
// HOLD EVERYTHING!!
// STOP THE PRESSES!!
// COUNT THE GATES OF CLAUSES 1..5 USING SHARED SUB-ORS!!
// Look at those 5 clauses:
//   Let:
//     x2 = r2 | c2
//     x3 = r3 | c1
//     x4 = r4 | c0
//   Wait:
//     Clause 3 = `r0 | r1 | c3 | c4 | x3 | x4`  (missing ONLY x2!)
//     Clause 4 = `r0 | r1 | c3 | c4 | x2 | x4`  (missing ONLY x3!)
//     Clause 5 = `r0 | r1 | c3 | c4 | x2 | x3`  (missing ONLY x4!)
//     Clause 1 = `r1 | x2 | x3 | x4`
//     Clause 2 = `c3 | x2 | x3 | x4`
//
// WAIT A SECOND!!
// Let `S = r0 | c4` (1 gate), `U = S | r1 | c3` (3 gates total).
// Wait: we ALREADY noticed that on the 6 variables `[x0, r1, c3, x2, x3, x4]` (cost 4 gates to create `x0=r0|c4, x2, x3, x4`),
// we want to compute `F(x0, r1, c3, x2, x3, x4)` in **10 gates** (total 4 + 10 = 14)!!
// Let's check RIGHT NOW by **EXACT** branch-and-bound / live-set search (or checking ALL 10-gate monotone circuits on 6 vars? Wait: 10 gates on 6 vars with live-set cuts is doable, OR let's first check `Th2(5)` in 9 gates!!)!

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

// Wait: let's check if ANY OTHER 4-gate or 3-gate OR-of-pairs reduction works, AND check if Th2(5) <= 9!
// Let's write a FAST live-set search (exact, same algorithm as L_meta_25471!) for:
//   1. Th2(5) in <= 9 monotone gates! (5 vars -> only 5 zeros and 10 ones = 50 separating pairs! Fits in a single BigInt!)
//   2. F(x0, r1, c3, x2, x3, x4) in <= 10 monotone gates! (6 vars -> 6 zeros and 13 ones!)

function liveSearchMono(nVars, ones, zeros, maxGates, label) {
  const nO = ones.length, nZ = zeros.length;
  const nPairs = nO * nZ;
  // Represent each wire as BigInt: low nO bits = values on ones, next nZ bits = values on zeros
  // Wait: even faster! Precompute `sep(w)` as a BigInt of length nPairs, or two 32-bit ints if nPairs <= 64!
  const fullO = (1 << nO) - 1;
  const fullZ = (1 << nZ) - 1;
  const init = [];
  for (let k = 0; k < nVars; k++) {
    let mo = 0, mz = 0;
    for (let i = 0; i < nO; i++) if ((ones[i] >>> k) & 1) mo |= 1 << i;
    for (let j = 0; j < nZ; j++) if ((zeros[j] >>> k) & 1) mz |= 1 << j;
    init.push([mo, mz]);
  }

  // Sep bitmask: pair (i, j) is separated by (mo, mz) iff bit i of mo is 1 AND bit j of mz is 0!
  // Let's store sep as array of nZ ints (each nO bits): for each zero j, which ones i have mo[i]=1 and mz[j]=0!
  // Wait: sep of a wire (mo, mz) on zero j is: ((mz >>> j) & 1) ? 0 : mo!
  // THAT'S SO FAST!! No BigInt needed! Just check for each j in 0..nZ-1:
  //   OR over all wires w in ws with !((w.mz >>> j) & 1) of w.mo === fullO!!
  // Wait: let's verify!
  // A wire w separates (one i, zero j) iff w(one i) = 1 AND w(zero j) = 0.
  // So a set of live wires `ws` covers ALL (i, j) pairs iff for EVERY j in 0..nZ-1:
  //   (OR_{w in ws, w(zero_j)=0} w.mo) === fullO!!
  // AND symmetric! For every i in 0..nO-1:
  //   (OR_{w in ws, w(one_i)=1} (~w.mz & fullZ)) === fullZ! (Equivalent!)
  // Using the `nZ` loop (only 5 or 6 iterations!!), `cutsFull(ws)` takes ~10 CPU instructions!!

  function cutsFull(wsO, wsZ, len) {
    for (let j = 0; j < nZ; j++) {
      const bit = 1 << j;
      let cov = 0;
      for (let k = 0; k < len; k++) {
        if ((wsZ[k] & bit) === 0) cov |= wsO[k];
      }
      if (cov !== fullO) return false;
    }
    return true;
  }

  let nodes = 0;
  let found = null;
  const path = [];

  function solve(k, extra, wsO, wsZ, len) {
    nodes++;
    if (found) return true;
    if (len === 1) {
      if (wsO[0] === fullO && wsZ[0] === 0) {
        found = [...path];
        return true;
      }
      return false;
    }
    if (k === 0) return false;
    // Also check if goal is already in ws
    for (let i = 0; i < len; i++) {
      if (wsO[i] === fullO && wsZ[i] === 0) {
        found = [...path];
        return true;
      }
    }

    // Pick a pair (i, j) from ws, combine with AND or OR -> z
    // Note: z must not be already in ws, and must not be 0 or all-1s!
    // Try keeping 0, 1 (i or j), or 2 (i and j) depending on `extra`!
    for (let i = 0; i < len; i++) {
      for (let j = i + 1; j < len; j++) {
        const aiO = wsO[i], aiZ = wsZ[i], bjO = wsO[j], bjZ = wsZ[j];
        for (let op = 0; op < 2; op++) {
          const zO = op === 0 ? (aiO & bjO) : (aiO | bjO);
          const zZ = op === 0 ? (aiZ & bjZ) : (aiZ | bjZ);
          if ((zO === 0 && zZ === 0) || (zO === fullO && zZ === fullZ)) continue;
          // Check z not in ws
          let dup = false;
          for (let t = 0; t < len; t++) if (wsO[t] === zO && wsZ[t] === zZ) { dup = true; break; }
          if (dup) continue;

          // Build r = ws \ {i, j} + z
          const nOArr = new Int32Array(len + 1);
          const nZArr = new Int32Array(len + 1);
          nOArr[0] = zO; nZArr[0] = zZ;
          let p = 1;
          for (let t = 0; t < len; t++) {
            if (t !== i && t !== j) { nOArr[p] = wsO[t]; nZArr[p] = wsZ[t]; p++; }
          }
          // keep neither (len - 1)
          if (cutsFull(nOArr, nZArr, p)) {
            path.push([op, aiO, aiZ, bjO, bjZ, 0]);
            if (solve(k - 1, extra, nOArr, nZArr, p)) return true;
            path.pop();
          }
          if (extra >= 1) {
            // keep i
            nOArr[p] = aiO; nZArr[p] = aiZ;
            if (cutsFull(nOArr, nZArr, p + 1)) {
              path.push([op, aiO, aiZ, bjO, bjZ, 1]);
              if (solve(k - 1, extra - 1, nOArr, nZArr, p + 1)) return true;
              path.pop();
            }
            // keep j
            nOArr[p] = bjO; nZArr[p] = bjZ;
            if (cutsFull(nOArr, nZArr, p + 1)) {
              path.push([op, aiO, aiZ, bjO, bjZ, 2]);
              if (solve(k - 1, extra - 1, nOArr, nZArr, p + 1)) return true;
              path.pop();
            }
          }
          if (extra >= 2) {
            // keep both
            nOArr[p] = aiO; nZArr[p] = aiZ;
            nOArr[p + 1] = bjO; nZArr[p + 1] = bjZ;
            if (cutsFull(nOArr, nZArr, p + 2)) {
              path.push([op, aiO, aiZ, bjO, bjZ, 3]);
              if (solve(k - 1, extra - 2, nOArr, nZArr, p + 2)) return true;
              path.pop();
            }
          }
        }
      }
    }
    return false;
  }

  const t0 = Date.now();
  const wsO = new Int32Array(nVars);
  const wsZ = new Int32Array(nVars);
  for (let i = 0; i < nVars; i++) { wsO[i] = init[i][0]; wsZ[i] = init[i][1]; }
  const extra = maxGates + 1 - nVars;
  const ok = solve(maxGates, extra, wsO, wsZ, nVars);
  console.log(`[LIVE-EXACT] ${label} <= ${maxGates} gates: ${ok ? 'FOUND!!' : 'IMPOSSIBLE'} (nodes=${nodes}, ${Date.now() - t0}ms)`);
  if (ok) console.log('  path:', found);
  return ok;
}

// Test 1: Th2(4) <= 6 (sanity check, should be IMPOSSIBLE fast!)
{
  const ones = [], zeros = [];
  for (let m = 0; m < 16; m++) {
    const c = (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1);
    if (c === 2) ones.push(m);
    if (c === 1) zeros.push(m);
  }
  liveSearchMono(4, ones, zeros, 6, 'Th2(4)');
  liveSearchMono(4, ones, zeros, 7, 'Th2(4)');
}

// Test 2: Th2(5) <= 9 (can Th2 of 5 vars be done in 9 gates instead of 10?!)
{
  const ones = [], zeros = [];
  for (let m = 0; m < 32; m++) {
    const c = (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1) + ((m >> 4) & 1);
    if (c === 2) ones.push(m);
    if (c === 1) zeros.push(m);
  }
  liveSearchMono(5, ones, zeros, 9, 'Th2(5)');
}
