'use strict';

// 100% EXHAUSTIVE CHECK of ALL remaining cases for L-meta-25468 (FanInTwo size <= 9 for A = 32435687)!
// Already proved exhaustively in task-55:
//   - u >= 3: impossible (b <= 6 => |supp| <= 7 < 8)
//   - u = 2, b = 7, |supp| = 8 (read-once tree): IMPOSSIBLE (0 solutions)
//   - u = 1, b = 8, |supp| = 9 (read-once tree): IMPOSSIBLE (0 solutions)
//
// Remaining cases for size <= 9:
//   - Case 3: u = 0 (monotone size <= 9) — quick check!
//   - Case 4: u = 1, b = 8, |supp| = 8 (4 rows + 4 cols, 8 binary gates + 1 NOT gate)!
//
// Let's analyze Case 4 with 100% mathematical precision:
// Fix (dropR, dropC), giving 8 input variables V = {v0..v7}.
// Let g = NOT(M) be the unique NOT gate.
// Step A: Find all non-monotone pairs (p, q) in {0..24} x {0..24} such that
//         vec_V(p) <= vec_V(q) and A(p) = 1 and A(q) = 0.
//         Since everything outside g is monotone, M MUST satisfy:
//         M(p) = 0 for all such p, and M(q) = 1 for all such q!
//         Let reqZero = bitmask of all such p, reqOne = bitmask of all such q.
//         Notice: if reqZero & reqOne != 0, then IMPOSSIBLE immediately!
//         Wait: can reqZero & reqOne != 0 happen? Let's check!
// Step B: In ANY circuit with b = 8 binary gates and |supp| = 8:
//         There is at most ONE shared wire (excess fan-out <= 1) in the output's cone!
//         Specifically, every wire in the circuit is either:
//           - read-once on its support S (size |S| - 1 binary gates), OR
//           - has excess 1 on its support S (size |S| binary gates).
//         Let's compute for every subset S of V (256 subsets):
//           - M0[S] = all monotone functions computable by a read-once tree on S (|S| - 1 binary gates).
//           - M1[S] = all monotone functions computable with excess 1 on S (|S| binary gates),
//                     i.e., either:
//                       * combining two subtrees on S1, S2 with S1 U S2 = S and |S1 & S2| = 1 (one shared input!), OR
//                       * one shared internal wire W in M0[T] (|T| >= 2) used twice!
//                       * OR one subtree in M1[S1] combined with M0[S2] (S1 disjoint S2)!
//         Wait: even simpler and 100% bug-free:
//         Let's track BOTH:
//           1. Case 4a: The excess-1 sharing happens INSIDE M (or between M and above M, i.e., a wire inside M is also used above g, OR M itself has excess 1):
//              Actually, let's enumerate ALL valid DAGs with b=8 binary gates, 1 NOT gate, and |supp|=8 cleanly via DP on (mask, excess, hasNot)!!
//              WAIT A SECOND!!
//              Can a wire W computed on subset T (|T| >= 2) be used TWICE (once inside L, once inside R) in a DAG with excess 1?!
//              YES! Let's be 100% careful!
//              In ANY DAG with excess 1 (b = |V| = 8 binary gates covering 8 inputs):
//              There is AT MOST ONE node `w` (either an input wire or a gate!) whose out-degree in the output's cone is 2 (all other nodes have out-degree 1)!
//              - Subcase 4.1: `w` is an INPUT wire (so the circuit is a TREE on 9 leaves: all 8 inputs, with ONE input duplicated!).
//                Every gate is a tree node, and 1 NOT gate sits on some edge!
//              - Subcase 4.2: `w` is a GATE (producing some 25-bit value `val(w)` from a read-once subtree on a subset `T` of size `t >= 2`, using `t - 1` binary gates and `n_w in {0, 1}` NOT gates!).
//                Then replacing BOTH uses of `w` by a fresh "virtual input" `w`, the rest of the circuit is a **TREE** with `8 - t + 2` leaves:
//                the `8 - t` inputs in `V \ T` (each appearing ONCE), PLUS TWO copies of `w`!!
//                Using `8 - (t - 1) = 9 - t` binary gates and `1 - n_w` NOT gates!!
//                Wait: what if `w` is the NOT gate itself (`n_w = 1`, `w = NOT(M)` used twice)? Covered by `n_w = 1`!
//                What if `w` is a monotone gate (`n_w = 0`) and one of its two uses goes into the NOT gate? Covered by `n_w = 0`, `1 - n_w = 1` NOT gate in the upper tree!
//                What if `w` is inside `M` and both uses of `w` are inside `M`? Covered by `n_w = 0`, `1 - n_w = 1` NOT gate in the upper tree!
//
// OMG!! SUBCASE 4.1 AND SUBCASE 4.2 ARE **100% EXHAUSTIVE** FOR ALL DAGs WITH b = 8, u = 1, |supp| = 8!!
// Let's double check that!
// In any rooted DAG (cone of output) with `b` binary gates, `u` unary gates, and `k` leaves (inputs):
// Sum of in-degrees of all nodes = `2b + u`.
// Sum of out-degrees of all non-root nodes = `2b + u`.
// Number of non-root nodes = `(b + u - 1) + k`.
// Since every non-root node in the cone has out-degree >= 1:
//   `sum_{v != root} (outdeg(v) - 1) = (2b + u) - (b + u - 1 + k) = b + 1 - k`!!
// For `b = 8, k = 8`:
//   `sum_{v != root} (outdeg(v) - 1) = 8 + 1 - 8 = 1`!!
// THEREFORE:
//   **EXACTLY ONE** node `w` in the entire cone has `outdeg(w) = 2`, and EVERY OTHER non-root node has `outdeg(v) = 1`!!
//   - If `w` is a leaf (input): Subcase 4.1 (tree with 1 duplicated input)!
//   - If `w` is an internal node (gate): its cone below `w` has `sum (outdeg - 1) = 0`, so `w` is computed by a **READ-ONCE TREE** on some subset `T` (`|T| >= 1`; if `|T|=1` then `w = NOT(input)`!), and contracting `w` into a fresh leaf appearing TWICE gives a **TREE** on `(V \ T) + {w, w}`!!
//   (Notice: if `w` is a NOT gate with `|T| = 1`, i.e., `w = NOT(input_i)` used twice, we MUST include `|T| = 1` with `n_w = 1` too! Good catch!!)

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

// First, check Case 3 (monotone <= 9):
// Wait: on 10 inputs, if u=0 and b=9, then |supp| <= 10.
// Can A be represented by a monotone circuit on 8 or 9 inputs? Let's check monotonicity on all subsets of size 8 and 9!
console.log('=== CHECK 0: Monotonicity of A on subsets of size 8 and 9 ===');
{
  let anyMono8 = false, anyMono9 = false;
  for (let dropR = 0; dropR < 5; dropR++) {
    for (let dropC = 0; dropC < 5; dropC++) {
      const vars = [];
      for (let i = 0; i < 5; i++) if (i !== dropR) vars.push(i);
      for (let j = 0; j < 5; j++) if (j !== dropC) vars.push(5 + j);
      // check if A is monotone on vars
      let mono = true;
      for (let p = 0; p < 25 && mono; p++) {
        if (!((TARGET >>> p) & 1)) continue;
        let vp = 0;
        for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> p) & 1) vp |= 1 << k;
        for (let q = 0; q < 25; q++) {
          if ((TARGET >>> q) & 1) continue;
          let vq = 0;
          for (let k = 0; k < 8; k++) if ((INPUTS[vars[k]] >>> q) & 1) vq |= 1 << k;
          if ((vp & vq) === vp) { mono = false; break; }
        }
      }
      if (mono) anyMono8 = true;
    }
  }
  for (let drop = 0; drop < 10; drop++) {
    const vars = [];
    for (let i = 0; i < 10; i++) if (i !== drop) vars.push(i);
    let mono = true;
    for (let p = 0; p < 25 && mono; p++) {
      if (!((TARGET >>> p) & 1)) continue;
      let vp = 0;
      for (let k = 0; k < 9; k++) if ((INPUTS[vars[k]] >>> p) & 1) vp |= 1 << k;
      for (let q = 0; q < 25; q++) {
        if ((TARGET >>> q) & 1) continue;
        let vq = 0;
        for (let k = 0; k < 9; k++) if ((INPUTS[vars[k]] >>> q) & 1) vq |= 1 << k;
        if ((vp & vq) === vp) { mono = false; break; }
      }
    }
    if (mono) anyMono9 = true;
  }
  console.log(`anyMono8=${anyMono8}, anyMono9=${anyMono9}`);
}

// Check read-once monotone on 10 inputs (u=0, b=9, |supp|=10):
// Wait: by L_meta_25472 (rectangle property of read-once monotone circuits!), any read-once monotone circuit on n+m inputs
// has the rectangle property (no induced 2x2 matching of 1s? Wait: A has (2,0)=1, (2,1)=1, (3,0)=1, (3,1)=0 — NO!
// Wait: (2,0)=1, (3,0)=1, (3,2)=1, (2,2)=0 violates the rectangle property!).
// Let's still verify read-once monotone on 10 inputs directly in 10ms!
{
  const N = 1 << 10;
  const dp = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < 10; i++) dp[1 << i].add(INPUTS[i]);
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const dst = dp[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      const s1 = dp[sub], s2 = dp[other];
      for (const a of s1) {
        for (const b of s2) {
          dst.add(a & b);
          dst.add(a | b);
        }
      }
    }
  }
  console.log('Read-once monotone on 10 inputs (b=9, u=0):', dp[N - 1].has(TARGET));
}

// NOW CHECK CASE 4: b = 8, u = 1, |supp| = 8 (EXACTLY ONE node w has outdeg = 2)!
// Wait: how can we check ALL 25 pairs (dropR, dropC) super fast?!
// First, exploit symmetry of A!
// Remember A's symmetries:
//   - S_3 on {(2,2), (3,1), (4,0)}: rows {2,3,4} with cols {2,1,0}
//   - Anti-transpose (u,v) -> (4-v, 4-u): swaps r0<->c4, r1<->c3, r2<->c2, r3<->c1, r4<->c0!
// Let's check all 25 pairs anyway (or canonical orbits first, then all 25)!
// Wait: let's check how many canonical orbits of (dropR, dropC) there are!
// Even better, how fast is ONE (dropR, dropC) check?!
// Look at Subcase 4.1 + 4.2 unified:
//   Let V be the 8 inputs (bits 0..7).
//   Step 1: Compute read-once DP on V with 0 and 1 NOTs:
//           ro[mask][0] = set of values computable by read-once monotone tree on mask
//           ro[mask][1] = set of values computable by read-once tree with 1 NOT on mask
//   Step 2: What is the set of ALL values computable on `mask` with `excess = 1` (meaning ONE node inside `mask` has outdeg 2) and `nots in {0, 1}`?
//           WAIT A SECOND!
//           Think about the LCA (lowest common ancestor) of the two uses of the unique fan-out-2 node `w`!
//           At the LCA node `u` (which covers some subset `M` of `V`):
//             - `w` covers some subset `T` (subset of `M`, `|T| >= 1`).
//             - The left child of `u` covers `L` (with `T ⊆ L`) and uses `w` ONCE (plus `L \ T` read-once).
//             - The right child of `u` covers `R` (with `T ⊆ R`, and `(L \ T) ∩ (R \ T) = ∅`, `L ∪ R = M`) and uses `w` ONCE (plus `R \ T` read-once).
//           So if we fix `T` (`1 <= |T| <= 8`) and `val(w)` in `ro[T][n_w]` (where `n_w in {0, 1}`):
//           We just run a tiny read-once DP on the `|V \ T| + 2` leaves = `(V \ T) ∪ {w_1, w_2}` (where `w_1, w_2` both have value `val(w)`), with `1 - n_w` NOT gates!!
//           WAIT A SECOND!!
//           What if `|T| = 1` and `n_w = 0`? That's Subcase 4.1 (`w` is an input wire)!
//           What if `|T| = 1` and `n_w = 1`? That's `w = NOT(input)` used twice (0 NOTs left above)!
//           What if `|T| >= 2`? That's Subcase 4.2 (`w` is a gate on `T` used twice)!
//
//           HOLD ON!! CHECK THE SIZE OF THAT!
//           If `|T| = 1` and `n_w = 0`: `|V \ T| + 2 = 9` leaves (7 distinct inputs + 2 copies of input `w`) with 1 NOT gate!
//           Wait: how many pairs `(T, val(w))` are there for a given `(dropR, dropC)`?
//           Let's print `ro[T][0].size` and `ro[T][1].size` first for ONE `(dropR, dropC)`!

function analyzeOneDrop(dropR, dropC) {
  const vars = [];
  for (let i = 0; i < 5; i++) if (i !== dropR) vars.push(i);
  for (let j = 0; j < 5; j++) if (j !== dropC) vars.push(5 + j);

  // Also compute non-monotone pairs on V!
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
  const conflict = (req0 & req1) !== 0;

  // Read-once DP on 8 vars (0 and 1 NOT)
  const N = 1 << 8;
  const ro0 = Array.from({ length: N }, () => new Set());
  const ro1 = Array.from({ length: N }, () => new Set());
  for (let i = 0; i < 8; i++) {
    const v = INPUTS[vars[i]];
    ro0[1 << i].add(v);
    ro1[1 << i].add((~v) & MASK);
  }
  for (let mask = 1; mask < N; mask++) {
    if ((mask & (mask - 1)) === 0) continue;
    const d0 = ro0[mask], d1 = ro1[mask];
    for (let sub = (mask - 1) & mask; sub > 0; sub = (sub - 1) & mask) {
      const other = mask ^ sub;
      if (sub > other) continue;
      for (const a of ro0[sub]) {
        for (const b of ro0[other]) {
          d0.add(a & b);
          d0.add(a | b);
        }
        for (const b of ro1[other]) {
          d1.add(a & b);
          d1.add(a | b);
        }
      }
      for (const a of ro1[sub]) {
        for (const b of ro0[other]) {
          d1.add(a & b);
          d1.add(a | b);
        }
      }
    }
    for (const a of d0) d1.add((~a) & MASK);
  }

  let tot0 = 0, tot1 = 0;
  for (let mask = 1; mask < N; mask++) {
    tot0 += ro0[mask].size;
    tot1 += ro1[mask].size;
  }
  return { conflict, req0, req1, tot0, tot1, ro0, ro1, vars };
}

console.log('\n=== CHECK 1: Analyzing all 25 (dropR, dropC) for non-monotone conflicts ===');
for (let dr = 0; dr < 5; dr++) {
  let line = `dropR=${dr}: `;
  for (let dc = 0; dc < 5; dc++) {
    const info = analyzeOneDrop(dr, dc);
    line += `dc=${dc}[conf=${info.conflict ? 'Y' : 'N'},r0=${info.req0.toString(2).replace(/0/g,'').length},r1=${info.req1.toString(2).replace(/0/g,'').length}] `;
  }
  console.log(line);
}
