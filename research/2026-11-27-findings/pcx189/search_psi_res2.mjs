// Deep search on Psi (2+1+1) WITH Res(2) rules (andIntro on B_h = x2h | x3h, etc.)!
// Variables of Psi:
//   1:A0, 2:A1, 3:A2  (note: ~A_h is a 2-term {~x0h, ~x1h}; A_h is TWO 1-terms x0h, x1h)
//   4:x20, 5:x21, 6:x22
//   7:x30, 8:x31, 9:x32
//   10:B0, 11:B1, 12:B2  (super-variables! B_h = x2h | x3h, ~B_h = ~x2h & ~x3h)
//
// Wait! Notice how clean the Res(2) rules are when we introduce super-variables B0, B1, B2!
// Let's check what clauses on {A0,A1,A2, x20..x22, x30..x32, B0,B1,B2} are valid in Res(2)!
// 1. Setup of A_h:
//    A0|A1 (cost 2), A0|A2 (cost 2), A1|A2 (cost 2)
//    ~A_h|~x2h (cost 1 each), ~A_h|~x3h (cost 1 each)
// 2. From ~A_h|~x2h and ~A_h|~x3h, via andIntro (cost 1): ~A_h|~B_h!
// 3. More generally, ANY two clauses `C | ~x2h` and `C | ~x3h` combine via andIntro (cost 1) to `C | ~B_h`!
// 4. ANY clause containing BOTH `x2h` and `x3h` (i.e. `C | x2h | x3h`) IS `C | B_h` (cost 0 — same exact KLine!!)!
// 5. Cutting `C | ~B_h` with `D | x2h | x3h` (= `D | B_h`) gives `C | D` in 1 step!
// 6. Cutting `C | ~A_h` with `D | A_h` gives `C | D` in 1 step!
// 7. Also we can apply andElim to `C | ~B_h` -> `C | ~x2h` or `C | ~x3h` (1 step).
//
// WAIT A SECOND!!
// What if we ALSO allow the dual pairing at hole h:
//   `~x0h | ~B_h` (cost 1 from H02_h, H03_h) and `~x1h | ~B_h` (cost 1 from H12_h, H13_h),
//   and then `andIntro` -> `~A_h | ~B_h` (cost 1)!
// Notice: deriving `~A_h | ~B_h` costs 3 EITHER WAY,
//   - via `~A_h|~x2h, ~A_h|~x3h`: intermediate lines are `~A_h|~x2h` and `~A_h|~x3h`
//   - via `~x0h|~B_h, ~x1h|~B_h`: intermediate lines are `~x0h|~B_h` and `~x1h|~B_h`!
//
// Let's do a SUPER-FAST search over Psi + Res(2) (rules 1-6 above) using:
// A) Exact DP with 3^9 states on Psi, PLUS 3 extra "super-branch" actions at each state s:
//    Branch on B_h (= x2h | x3h) when BOTH x2h and x3h are unassigned!!
//    WAIT A SECOND!! STOP AND CHECK WHAT BRANCHING ON B_h MEANS IN A DECISION TREE!!
//    - False branch (`B_h = false`): sets BOTH `x2h = false` AND `x3h = false`!!
//      If the clause derived on the False branch contains BOTH `x2h` and `x3h` (i.e. `B_h`),
//      then it can be cut against a clause containing `~B_h` (derived on the True branch)!
//    - Wait: on the True branch (`B_h = true`), either `x2h = true` OR `x3h = true`:
//      If `x2h = true` derives `C | ~x2h` and `x3h = true` derives `C | ~x3h` (SAME `C`!),
//      then `andIntro` merges them into `C | ~B_h` (1 step), and cutting with `D | x2h | x3h` gives `C | D` (1 step)!
//      Wait: if `C` is ALREADY `~A_h`, then `~A_h | ~x2h` and `~A_h | ~x3h` are ALREADY axioms of Psi,
//      so `~A_h | ~B_h` only costs 1 step (and if reused, 0 extra!)!!
//
// Let's implement BOTH:
// 1) A general Res(2) proof searcher on Psi (using actual KLine representation on the 9 vars of Psi,
//    where ~A_h is treated as a 2-term that can't be andIntro'd, and x2h, x3h are 1-terms that CAN be andIntro'd!).
// 2) Exact DAG minimization of ALL near-optimal Resolution + B_h-cut proofs of Psi!

const N = 9; // 1:A0,2:A1,3:A2, 4:x20,5:x21,6:x22, 7:x30,8:x31,9:x32
// Extended literals: 1..9 positive, -1..-9 negative, PLUS 10:B0, 11:B1, 12:B2 and -10:~B0, -11:~B1, -12:~B2!
// Wait: a clause containing 4 and 7 has B0 (=10) automatically!
// Let's represent a Psi-Res(2) line directly as a sorted set of terms:
//   singletons: 1..9, -1..-9 (representing A0..A2, ~A0..~A2, x20..x32, ~x20..~x32)
//   and 2-terms on {4..9, -4..-9}: e.g. [-4,-7] = ~B0, [-5,-8] = ~B1, [-6,-9] = ~B2!
//   (and even other 2-terms like [-4,-5] = ~x20 & ~x21, [4,7] = x20 & x30, etc.!)

const psiAxioms = [
  [1, 2], [1, 3], [2, 3],
  [-1, -4], [-2, -5], [-3, -6],
  [-1, -7], [-2, -8], [-3, -9],
  [4, 5, 6],
  [7, 8, 9],
  [-4, -7], [-5, -8], [-6, -9]
];

const norm = c => [...new Set(c)].sort((a, b) => a - b);
const key = c => c.join(',');

function resolve(c1, c2) {
  const out = [];
  for (const l of c1) {
    if (c2.includes(-l)) {
      const res = [];
      let taut = false;
      for (const x of c1) if (x !== l) res.push(x);
      for (const x of c2) if (x !== -l) {
        if (res.includes(-x)) { taut = true; break; }
        if (!res.includes(x)) res.push(x);
      }
      if (!taut) out.push(norm(res));
    }
  }
  return out;
}

// Compute the EXACT minimum pure-resolution + B_h-cut DAG size on Psi!
// Wait: in search_211.mjs, we found a 19-step pure resolution DAG, which compressed to 18 with ~A1|~B1!
// Let's find ALL pure-resolution DAGs on Psi with <= 21 steps, and for EACH one, check its exact Res(2)-compressed size!
// How to compress ANY resolution proof of Psi with Res(2) ~B_h cuts?
// Suppose a proof derives `C` by resolving `D | x2h | x3h` (or deriving `D | x2h | x3h`) with `E | ~x2h` and `E | ~x3h`!
// Better: ALSO allow `~A0|~B0`, `~A1|~B1`, `~A2|~B2` DIRECTLY in the clause pool (representing `~B_h` as literal `-10, -11, -12`)!
// Look how clean that is:
// Add `~A_h | ~B_h` (cost 1 to derive from `~A_h|~x2h` and `~A_h|~x3h`) to the axioms,
// AND allow ANY clause containing BOTH `4+h` and `7+h` to resolve with `-(10+h)` (removing BOTH `4+h` and `7+h`)!!
// WAIT A SECOND!!
// What about `~x2h & ~x3h` with ANY other rest `C` (like `C | ~x2h` and `C | ~x3h` -> `C | ~B_h`),
// OR `~x2h & ~x2k` (same pigeon, two holes!)?
// First let's test the `~B_h` super-literal extension with exact 3^9 DP + massive randomized DAG search!

const pow3 = [1];
for (let i = 0; i <= N; i++) pow3.push(pow3[i] * 3);

// Clauses with optional ~B0 (-10), ~B1 (-11), ~B2 (-12):
// Semantics: ~B_h is satisfied iff x2h=F AND x3h=F (so falsified iff x2h=T OR x3h=T).
// Wait: in a decision tree, we can branch on:
//   - any unassigned var v in 1..9: T (v=T) and F (v=F)
//   - any hole h in 0..2 where x2h and x3h are BOTH unassigned:
//       Branch on B_h:
//         False branch: x2h=F AND x3h=F!
//         True branch: we only allow using a clause `~A_h | ~B_h` directly (which is falsified if A_h=T!)?
//         WAIT A SECOND!!
//         If A_h=T (already assigned true!), then `~A_h | ~B_h` IS ALREADY FALSIFIED whenever B_h=T (i.e. x2h=T or x3h=T)!!
//         So at ANY state `s` where `A_h = T`, `x2h = undef`, `x3h = undef`:
//         We can IMMEDIATELY jump to `s' = s[x2h=F, x3h=F]` at cost 1 (cutting with `~A_h | ~B_h`)!!
//         WHOA!! CHECK THAT!!
//         Let's verify! Suppose `s'` derives a clause `D` falsified by `s'` (so `D` may contain `x2h`, `x3h`, and negations of other literals of `s`).
//         - If `D` contains BOTH `x2h` and `x3h`, then cutting `~A_h | ~B_h` against `D` gives `~A_h | (D \ {x2h, x3h})`, which IS falsified by `s` (since `A_h = T` in `s`)!! Cost = 1 step (plus 1 if `~A_h|~B_h` wasn't built yet)!
//         - If `D` contains only `x2h`, then cutting `~A_h | ~x2h` against `D` gives `~A_h | (D \ {x2h})`! Cost = 1 step!
//         - If `D` contains only `x3h`, same with `~A_h | ~x3h`!
//         - What if `A_h` is NOT assigned true in `s`, we can STILL jump `s -> s[x2h=F, x3h=F]` AND `s[A_h=F]`?
//           YES!! Because cutting `D` (from `s[x2h=F,x3h=F]`) with `~A_h | ~B_h` gives `~A_h | (D \ {x2h,x3h})`, and then resolving that with `E` (from `s[A_h=F]`, which contains `A_h`) gives `(D \ {x2h,x3h}) | (E \ {A_h})` in 2 steps!!
//         - AND EVEN MORE GENERAL: for ANY two holes or ANY single pigeon:
//           We can ALWAYS branch on `B_h`:
//             if we have derived `C | ~B_h`? In a tree, `B_h = T` means `x2h=T OR x3h=T`, so it splits into `s[x2h=T]` and `s[x3h=T]` (and if both derive the same rest `C`, `andIntro` gives `C | ~B_h`)!

// Let's compute DP with the `~A_h | ~B_h` jump!
const fals = new Int32Array(pow3[N]).fill(-1);
for (let s = 0; s < pow3[N]; s++) {
  const val = new Int32Array(N + 1);
  let tmp = s;
  for (let v = 1; v <= N; v++) { val[v] = tmp % 3; tmp = Math.floor(tmp / 3); }
  for (let ci = 0; ci < psiAxioms.length; ci++) {
    let ok = true;
    for (const l of psiAxioms[ci]) {
      const v = Math.abs(l), want = l > 0 ? 1 : 2;
      if (val[v] !== (3 - want)) { ok = false; break; }
    }
    if (ok) { fals[s] = ci; break; }
  }
}

// dp[s] = min steps in tree-like Psi + ~A_h|~B_h cuts (not counting the 1-time cost of building ~A_h|~B_h)
const dp = new Int32Array(pow3[N]).fill(999);
for (let s = pow3[N] - 1; s >= 0; s--) {
  if (fals[s] !== -1) { dp[s] = 0; continue; }
  const val = new Int32Array(N + 1);
  let tmp = s;
  for (let v = 1; v <= N; v++) { val[v] = tmp % 3; tmp = Math.floor(tmp / 3); }

  let best = 999;
  for (let v = 1; v <= N; v++) {
    if (val[v] === 0) {
      const c = dp[s + pow3[v - 1]] + dp[s + 2 * pow3[v - 1]] + 1;
      if (c < best) best = c;
    }
  }
  // Also allow ~A_h | ~B_h shortcut when A_h = T (val[1+h] === 1) and x2h, x3h both unassigned!
  for (let h = 0; h < 3; h++) {
    const aV = 1 + h, x2 = 4 + h, x3 = 7 + h;
    if (val[aV] === 1 && val[x2] === 0 && val[x3] === 0) {
      const sFF = s + 2 * pow3[x2 - 1] + 2 * pow3[x3 - 1];
      const c = dp[sFF] + 1;
      if (c < best) best = c;
    }
  }
  dp[s] = best;
}
console.log('Min tree steps on Psi with ~A_h|~B_h jumps (excl build):', dp[0]);

// Now extract thousands of DAGs with slack and compute EXACT total PHP(4,3) length!
// IMPORTANT: ALSO only count the Psi setup clauses ACTUALLY USED!!
// Setup costs of Psi axioms (ci = 0..13):
//   0: [1,2] (A0|A1) -> needs 2 steps (P0, P1, H01_2)
//   1: [1,3] (A0|A2) -> needs 2 steps (P0, P1, H01_1)
//   2: [2,3] (A1|A2) -> needs 2 steps (P0, P1, H01_0)
//   3..5: [-1,-4], [-2,-5], [-3,-6] -> 1 step each (~A_h|~x2h)
//   6..8: [-1,-7], [-2,-8], [-3,-9] -> 1 step each (~A_h|~x3h)
//   9..13: P2, P3, H23_0, H23_1, H23_2 -> 0 steps (already axioms!)
//   Extra: ~A_h|~B_h -> needs ~A_h|~x2h (1), ~A_h|~x3h (1), plus 1 andIntro = 3 total (or +1 if both already used!)

function runTrial(slack) {
  // Clauses represented as sorted arrays of ints in -12..12 (10,11,12 = B0,B1,B2; -10,-11,-12 = ~B0,~B1,~B2)
  // Actually keep x2h, x3h explicit! Only ~B_h is represented as -10,-11,-12.
  const cm = new Map();
  const steps = []; // { out, p1, p2, kind }
  const usedPsiAx = new Set();
  const usedNB = new Set(); // holes h where ~A_h|~B_h is used

  function getAx(ci) {
    const c = norm(psiAxioms[ci]);
    const k = key(c);
    if (!cm.has(k)) cm.set(k, { c, id: cm.size, ax: ci });
    return cm.get(k);
  }
  function getNB(h) {
    const c = norm([-(1 + h), -(10 + h)]);
    const k = key(c);
    if (!cm.has(k)) cm.set(k, { c, id: cm.size, nb: h });
    return cm.get(k);
  }

  function ext(s) {
    if (fals[s] !== -1) {
      const val = new Int32Array(N + 1);
      let tmp = s;
      for (let v = 1; v <= N; v++) { val[v] = tmp % 3; tmp = Math.floor(tmp / 3); }
      const fl = [];
      for (let ci = 0; ci < psiAxioms.length; ci++) {
        let ok = true;
        for (const l of psiAxioms[ci]) {
          const v = Math.abs(l), want = l > 0 ? 1 : 2;
          if (val[v] !== (3 - want)) { ok = false; break; }
        }
        if (ok) fl.push(ci);
      }
      return getAx(fl[Math.floor(Math.random() * fl.length)]);
    }
    const val = new Int32Array(N + 1);
    let tmp = s;
    for (let v = 1; v <= N; v++) { val[v] = tmp % 3; tmp = Math.floor(tmp / 3); }

    const cands = [];
    for (let v = 1; v <= N; v++) {
      if (val[v] === 0) {
        const c = dp[s + pow3[v - 1]] + dp[s + 2 * pow3[v - 1]] + 1;
        if (c <= dp[s] + slack) cands.push({ type: 'var', v });
      }
    }
    for (let h = 0; h < 3; h++) {
      const aV = 1 + h, x2 = 4 + h, x3 = 7 + h;
      if (val[aV] === 1 && val[x2] === 0 && val[x3] === 0) {
        const sFF = s + 2 * pow3[x2 - 1] + 2 * pow3[x3 - 1];
        const c = dp[sFF] + 1;
        if (c <= dp[s] + slack) cands.push({ type: 'nb', h, sFF });
      }
    }
    const pick = cands[Math.floor(Math.random() * cands.length)];
    if (pick.type === 'nb') {
      const h = pick.h;
      const x2 = 4 + h, x3 = 7 + h;
      const rFF = ext(pick.sFF);
      const has2 = rFF.c.includes(x2);
      const has3 = rFF.c.includes(x3);
      if (!has2 && !has3) return rFF;
      if (has2 && !has3) {
        const ax = getAx(3 + h); // [-aV, -x2]
        const res = resolve(rFF.c, ax.c)[0];
        const k = key(res);
        if (!cm.has(k)) {
          const obj = { c: res, id: cm.size };
          cm.set(k, obj);
          steps.push({ out: obj, p1: rFF, p2: ax, kind: 'res' });
        }
        return cm.get(k);
      }
      if (!has2 && has3) {
        const ax = getAx(6 + h); // [-aV, -x3]
        const res = resolve(rFF.c, ax.c)[0];
        const k = key(res);
        if (!cm.has(k)) {
          const obj = { c: res, id: cm.size };
          cm.set(k, obj);
          steps.push({ out: obj, p1: rFF, p2: ax, kind: 'res' });
        }
        return cm.get(k);
      }
      // BOTH x2 and x3 are in rFF! Cut with ~A_h | ~B_h!
      const nb = getNB(h);
      const res = norm([...rFF.c.filter(x => x !== x2 && x !== x3), -(1 + h)]);
      const k = key(res);
      if (!cm.has(k)) {
        const obj = { c: res, id: cm.size };
        cm.set(k, obj);
        steps.push({ out: obj, p1: nb, p2: rFF, kind: `cutNB(${h})` });
      }
      return cm.get(k);
    } else {
      const v = pick.v;
      const rT = ext(s + pow3[v - 1]);
      if (!rT.c.includes(-v)) return rT;
      const rF = ext(s + 2 * pow3[v - 1]);
      if (!rF.c.includes(v)) return rF;
      const res = resolve(rT.c, rF.c)[0];
      const k = key(res);
      if (!cm.has(k)) {
        const obj = { c: res, id: cm.size };
        cm.set(k, obj);
        steps.push({ out: obj, p1: rF, p2: rT, kind: 'res' });
      }
      return cm.get(k);
    }
  }

  const root = ext(0);
  // Prune to reachable from root
  const stepMap = new Map(steps.map(x => [x.out.id, x]));
  const used = new Set();
  const stack = [root];
  while (stack.length) {
    const obj = stack.pop();
    if (used.has(obj.id)) continue;
    used.add(obj.id);
    if (obj.ax !== undefined) usedPsiAx.add(obj.ax);
    else if (obj.nb !== undefined) usedNB.add(obj.nb);
    else {
      const st = stepMap.get(obj.id);
      stack.push(st.p1, st.p2);
    }
  }
  const activeSteps = steps.filter(x => used.has(x.out.id));
  // Compute exact total PHP(4,3) lines!
  let setup = 0;
  for (let ci = 0; ci < 3; ci++) if (usedPsiAx.has(ci)) setup += 2;
  for (let h = 0; h < 3; h++) {
    if (usedNB.has(h)) {
      // Need ~A_h|~x2h, ~A_h|~x3h, and ~A_h|~B_h = 3 steps!
      setup += 3;
    } else {
      if (usedPsiAx.has(3 + h)) setup += 1;
      if (usedPsiAx.has(6 + h)) setup += 1;
    }
  }
  const total = 22 + setup + activeSteps.length;
  return { total, setup, psiSteps: activeSteps.length, activeSteps, usedPsiAx, usedNB };
}

let best = 999;
let bestObj = null;
for (let t = 0; t < 20000; t++) {
  const slack = t < 5000 ? 0 : (t < 13000 ? 1 : 2);
  const res = runTrial(slack);
  if (res.total < best) {
    best = res.total;
    bestObj = res;
    console.log(`Trial ${t} (slack=${slack}): TOTAL = ${best} (setup=${res.setup}, psiSteps=${res.psiSteps}, usedNB=[${[...res.usedNB]}])`);
  }
}
if (bestObj) {
  console.log(`\nBest found: TOTAL = ${bestObj.total}`);
  for (const s of bestObj.activeSteps) {
    console.log(`  [${s.p1.c}] + [${s.p2.c}] -> [${s.out.c}]  (${s.kind})`);
  }
}
