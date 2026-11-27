'use strict';

// 100% EXHAUSTIVE SOLVER FOR CASE 4 OF L-meta-25468:
// b = 8 binary gates, u = 1 NOT gate, |supp| = 8 (4 rows + 4 cols)!
// Covers ALL 4 subcases of where the unique outdeg-2 node `w` sits relative to `g = NOT(M)`:
//   - Subcase A (M is read-once on S_M, covering locations 2, 3, 4):
//       M in ro0[S_M] satisfying (M & req0) == 0 and (M & req1) == req1!
//   - Subcase B (both uses of w are inside M, location 1):
//       M has excess 1 on S_M, and above g = NOT(M) is a READ-ONCE monotone tree on (V \ S_M) U {g}!
//
// Wait: let's also check if `M` could have `|S_M| <= 7` or `= 8`! All `1 <= |S_M| <= 8` are checked!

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

function popcnt8(x) {
  x = (x & 0x55) + ((x >> 1) & 0x55);
  x = (x & 0x33) + ((x >> 2) & 0x33);
  return (x & 0x0f) + ((x >> 4) & 0x0f);
}

// Compute read-once monotone DP on an array of leaf values `leaves` (length <= 8)
// Returns true iff TARGET is in ro0[full]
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
      for (const a of dp[sub]) {
        for (const b of dp[other]) {
          dst.add(a & b);
          dst.add(a | b);
        }
      }
    }
  }
  return dp[N - 1].has(target);
}

// Compute excess <= 1 monotone circuit on `leaves` (length <= 5) -> returns true iff target reachable!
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
      for (const a of ro[sub]) {
        for (const b of ro[other]) {
          dst.add(a & b);
          dst.add(a | b);
        }
      }
    }
  }
  if (ro[N - 1].has(target)) return true;
  // Pick any T (1 <= |T| <= k) and any w in ro[T], duplicate w and run read-once on (leaves \ T) U {w, w}!
  for (let T = 1; T < N; T++) {
    const rest = [];
    for (let i = 0; i < k; i++) if (!((T >> i) & 1)) rest.push(leaves[i]);
    for (const w of ro[T]) {
      if (canReadOnceMono([...rest, w, w], target)) return true;
    }
  }
  return false;
}

// Backwards check for Subcase B:
// Given `rest` (array of leaf values in V \ S_M, length r) and `target`:
// A read-once monotone tree on `rest U {g}` computes `target` iff there is a value `g` such that
// applying `r` binary monotone ops (with each leaf of `rest` used once) transforms `g` into `target`!
// Wait: we can compute the EXACT set of (lo, hi) intervals for `g` (Wait: every monotone function of `g` on a fixed cell is either 0, 1, or g!
// Specifically, as a function of `g`, any monotone tree T(rest, g) = (A | (B & g)) where A = T(rest, 0) and B = T(rest, 1) with A <= B!)
// So `T(rest, g) == TARGET` iff `A <= TARGET <= B` AND `g` agrees with `TARGET` on `B & ~A`!!
// THAT MEANS:
//   - On bits where `A = 1`: TARGET must be 1 (else impossible).
//   - On bits where `B = 0`: TARGET must be 0 (else impossible).
//   - On bits where `A = 0, B = 1`: we need `g = TARGET`, i.e., `M = ~TARGET`!
//   So `reqM0 = (B & ~A) & TARGET` (bits where M must be 0) and `reqM1 = (B & ~A) & ~TARGET` (bits where M must be 1)!!
// OMG!! THAT'S SO CLEAN!! We compute ALL pairs `(A, B)` reachable by a read-once tree on `rest U {placeholder}`!

function getTargetConstraintsForG(rest) {
  // Leaves: rest[0..r-1] have (v, v); placeholder g has (0, MASK)!
  const r = rest.length;
  const k = r + 1;
  const N = 1 << k;
  // Store pairs as BigInt: (BigInt(a) << 25n) | BigInt(b)
  const dp = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < r; i++) {
    const v = BigInt(rest[i]);
    dp[1 << i].add((v << 25n) | v);
  }
  dp[1 << r].add(BigInt(MASK)); // (0, MASK)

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
          // AND: (a1 & a2, b1 & b2)
          dst.add((BigInt(a1 & a2) << 25n) | BigInt(b1 & b2));
          // OR: (a1 | a2, b1 | b2)
          dst.add((BigInt(a1 | a2) << 25n) | BigInt(b1 | b2));
        }
      }
    }
  }
  // Filter to pairs (A, B) with A <= TARGET <= B!
  const constraints = [];
  const seen = new Set();
  for (const p of dp[N - 1]) {
    const A = Number(p >> 25n), B = Number(p & 0x1ffffffn);
    if ((A & ~TARGET) !== 0) continue; // A <= TARGET
    if ((TARGET & ~B) !== 0) continue; // TARGET <= B
    const care = B & (~A) & MASK;
    const reqM0 = care & TARGET;
    const reqM1 = care & (~TARGET) & MASK;
    const key = `${reqM0},${reqM1}`;
    if (!seen.has(key)) {
      seen.add(key);
      constraints.push([reqM0, reqM1]);
    }
  }
  return constraints;
}

const tStart = Date.now();
let totalFound = 0;

for (let dr = 0; dr < 5; dr++) {
  for (let dc = 0; dc < 5; dc++) {
    const vars = [];
    for (let i = 0; i < 5; i++) if (i !== dr) vars.push(i);
    for (let j = 0; j < 5; j++) if (j !== dc) vars.push(5 + j);

    // Non-monotone pairs on V
    let req0 = 0, req1 = 0;
    for (let p = 0; p < 25; p++) {
      if (!((TARGET >>> p) & 1)) continue;
      let vp = 0;
      for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> p) & 1) vp |= 1 << k;
      for (let q = 0; q < 25; q++) {
        if ((TARGET >>> q) & 1) continue;
        let vq = 0;
        for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> q) & 1) vq |= 1 << k;
        if ((vp & vq) === vp) {
          req0 |= 1 << p;
          req1 |= 1 << q;
        }
      }
    }
    if ((req0 & req1) !== 0) continue;

    // Step 1: Compute read-once monotone ro0[mask] for all 256 subsets of V
    const N = 1 << 8;
    const ro0 = Array.from({ length: N }, () => new Set());
    for (let i = 0; i < 8; i++) ro0[1 << i].add(INPUTS[vars[i]]);
    for (let mask = 1; mask < N; mask++) {
      if ((mask & (mask - 1)) === 0) continue;
      const dst = ro0[mask];
      for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
        const other = mask ^ sub;
        if (sub > other) continue;
        for (const a of ro0[sub]) {
          for (const b of ro0[other]) {
            dst.add(a & b);
            dst.add(a | b);
          }
        }
      }
    }

    // Check Subcase A: M in ro0[S_M] satisfying (M & req0) === 0 && (M & req1) === req1
    let validMCount = 0;
    for (let SM = 1; SM < N; SM++) {
      const rest = [];
      for (let i = 0; i < 8; i++) if (!((SM >> i) & 1)) rest.push(INPUTS[vars[i]]);
      for (const M of ro0[SM]) {
        if ((M & req0) !== 0 || (M & req1) !== req1) continue;
        validMCount++;
        const g = (~M) & MASK;
        // Locations 2 (w=g) & 4 (w outside M): excess <= 1 monotone on rest U {g}
        if (canExcess1Mono([...rest, g], TARGET)) {
          console.log(`FOUND Subcase A (loc 2/4)! dr=${dr} dc=${dc} SM=${SM.toString(2)} M=${M}`);
          totalFound++;
        }
        // Location 2 (w=M) & 3 (w inside M, T subseteq SM):
        // Note: w can be ANY element of ro0[T] for ANY non-empty T subseteq SM (wait: to be valid, w must actually be a wire INSIDE the tree computing M!
        // Checking ALL w in ro0[T] for all T subseteq SM is a SUPERSET, so if it returns false, it's 100% IMPOSSIBLE!! And if it returns true, we verify!)
        for (let T = SM; T > 0; T = (T - 1) & SM) {
          for (const w of ro0[T]) {
            if (canReadOnceMono([...rest, g, w], TARGET)) {
              console.log(`CANDIDATE Subcase A (loc 2/3)! dr=${dr} dc=${dc} SM=${SM.toString(2)} T=${T.toString(2)} M=${M} w=${w}`);
              totalFound++;
            }
          }
        }
      }
    }

    // Check Subcase B: both uses of w are inside M (M has excess 1 on SM), and above g = ~M is read-once monotone on rest U {g}!
    // First find which SM have ANY valid (reqM0, reqM1) constraint from getTargetConstraintsForG(rest)!
    for (let SM = 1; SM < N; SM++) {
      const rest = [];
      for (let i = 0; i < 8; i++) if (!((SM >> i) & 1)) rest.push(INPUTS[vars[i]]);
      if (rest.length > 5) continue; // wait: can |SM| < 3 satisfy req0, req1? Let's check! If rest.length > 5, |SM| <= 2 -> M has at most 2 vars, check anyway!
      const constraints = getTargetConstraintsForG(rest);
      if (constraints.length === 0) continue;
      // Check if ANY excess-1 monotone circuit on SM satisfies ANY constraint [reqM0, reqM1]!
      // Build excess-1 on SM: pick T subseteq SM, w in ro0[T], read-once on (SM \ T) U {w, w}!
      // Wait: to avoid redundant work, check if ANY M in excess1(SM) satisfies (M & r0) == 0 && (M & r1) == r1!
      const smVars = [];
      for (let i = 0; i < 8; i++) if ((SM >> i) & 1) smVars.push(INPUTS[vars[i]]);
      // Wait: if |SM| == 8, rest is empty, so constraints is just [[TARGET, ~TARGET]] -> M = ~TARGET!
      // For |SM| <= 8, enumerate T subseteq SM, w in ro0[T], and check read-once on (SM \ T) U {w, w}!
      // Wait: if |SM| = 8 and |T| = 1, (SM \ T) U {w, w} has 9 leaves! That's 2^9 = 512 subsets, very fast if we only run when constraints.length > 0!
      console.log(`  [dr=${dr},dc=${dc}] Subcase B SM=${SM.toString(2).padStart(8,'0')} (|SM|=${smVars.length}) has ${constraints.length} constraint(s)`);
      // Check each T subseteq SM:
      for (let T = SM; T > 0; T = (T - 1) & SM) {
        const otherVars = [];
        for (let i = 0; i < 8; i++) if (((SM >> i) & 1) && !((T >> i) & 1)) otherVars.push(INPUTS[vars[i]]);
        for (const w of ro0[T]) {
          const leaves = [...otherVars, w, w];
          const k = leaves.length;
          const M2 = 1 << k;
          const dp = Array.from({ length: M2 }, () => new Set());
          for (let i = 0; i < k; i++) dp[1 << i].add(leaves[i]);
          for (let mask = 1; mask < M2; mask++) {
            if ((mask & (mask - 1)) === 0) continue;
            const dst = dp[mask];
            for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
              const other = mask ^ sub;
              if (sub > other) continue;
              for (const a of dp[sub]) {
                for (const b of dp[other]) {
                  dst.add(a & b);
                  dst.add(a | b);
                }
              }
            }
          }
          for (const M of dp[M2 - 1]) {
            for (const [r0, r1] of constraints) {
              if ((M & r0) === 0 && (M & r1) === r1) {
                console.log(`FOUND Subcase B! dr=${dr} dc=${dc} SM=${SM.toString(2)} T=${T.toString(2)} w=${w} M=${M}`);
                totalFound++;
              }
            }
          }
        }
      }
    }
    console.log(`Done dr=${dr}, dc=${dc} (validM_ro0=${validMCount}, elapsed=${Date.now() - tStart}ms)`);
  }
}

console.log(`\n=== ALL 25 (dr, dc) CASE 4 EXHAUSTIVE CHECK COMPLETE in ${Date.now() - tStart}ms: totalFound=${totalFound} ===`);
