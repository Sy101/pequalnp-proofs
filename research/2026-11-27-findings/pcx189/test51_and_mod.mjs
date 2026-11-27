import {
  lit, neg, litStr, makeTerm, canonLine, lineKey, lineStr,
  phpAxioms, applyAndIntro, applyAndElim, applyCut, verifyProof
} from './sim.mjs';

function build51() {
  const steps = [];
  const idx = new Map();
  function add(step) {
    const L = canonLine(step.line);
    step.line = L;
    const k = lineKey(L);
    if (idx.has(k)) return idx.get(k);
    const id = steps.length;
    steps.push(step);
    idx.set(k, id);
    return id;
  }
  const axs = phpAxioms();
  for (const a of axs) add({ rule: 'ax', line: a });
  const P = p => idx.get(lineKey(canonLine([lit(p,0,true), lit(p,1,true), lit(p,2,true)])));
  const H = (p1, p2, h) => idx.get(lineKey(canonLine([lit(p1,h,false), lit(p2,h,false)])));
  function cut(cId, dId, t) {
    const L = applyCut(steps[cId].line, steps[dId].line, t);
    if (!L) throw new Error(`Bad cut ${cId},${dId} on ${t}`);
    return add({ rule: 'cut', c: cId, d: dId, t, line: L });
  }
  function andI(cId, dId, t1, t2) {
    const L = applyAndIntro(steps[cId].line, steps[dId].line, t1, t2);
    if (!L) throw new Error(`Bad andI ${cId},${dId}`);
    return add({ rule: 'andIntro', c: cId, d: dId, t1, t2, line: L });
  }
  const nA = h => makeTerm([lit(0,h,false), lit(1,h,false)]);
  const nB = h => makeTerm([lit(2,h,false), lit(3,h,false)]);

  // Module 1: ~A2 | B0, ~A2 | B1 (8 steps)
  const d1 = andI(H(0,2,2), H(1,2,2), lit(0,2,false), lit(1,2,false)); // ~A2 | ~x22
  const d2 = andI(H(0,3,2), H(1,3,2), lit(0,2,false), lit(1,2,false)); // ~A2 | ~x32
  const d3 = cut(P(2), d1, lit(2,2,true));                             // ~A2 | x20 | x21
  const d4 = cut(P(3), d2, lit(3,2,true));                             // ~A2 | x30 | x31
  const d5 = cut(d4, H(2,3,0), lit(3,0,true));                         // ~A2 | ~x20 | x31
  const d6 = cut(d3, d5, lit(2,0,true));                               // ~A2 | B1
  const d7 = cut(d4, H(2,3,1), lit(3,1,true));                         // ~A2 | ~x21 | x30
  const d8 = cut(d3, d7, lit(2,1,true));                               // ~A2 | B0

  // Module 2: ~B0 | A1, ~B0 | A2 (8 steps)
  const d9  = andI(H(0,2,0), H(0,3,0), lit(2,0,false), lit(3,0,false)); // ~B0 | ~x00
  const d10 = andI(H(1,2,0), H(1,3,0), lit(2,0,false), lit(3,0,false)); // ~B0 | ~x10
  const d11 = cut(P(0), d9, lit(0,0,true));                             // ~B0 | x01 | x02
  const d12 = cut(P(1), d10, lit(1,0,true));                            // ~B0 | x11 | x12
  const d13 = cut(d12, H(0,1,1), lit(1,1,true));                        // ~B0 | ~x01 | x12
  const d14 = cut(d11, d13, lit(0,1,true));                             // ~B0 | A2
  const d15 = cut(d12, H(0,1,2), lit(1,2,true));                        // ~B0 | ~x02 | x11
  const d16 = cut(d11, d15, lit(0,2,true));                             // ~B0 | A1

  // Hole 1: ~A1 | ~B1 (3 steps)
  const d17 = andI(H(0,2,1), H(1,2,1), lit(0,1,false), lit(1,1,false)); // ~A1 | ~x21
  const d18 = andI(H(0,3,1), H(1,3,1), lit(0,1,false), lit(1,1,false)); // ~A1 | ~x31
  const d19 = andI(d17, d18, lit(2,1,false), lit(3,1,false));           // ~A1 | ~B1

  // A1 | A2 (2 steps) and B0 | B1 (2 steps)
  const d20 = cut(P(1), H(0,1,0), lit(1,0,true));
  const d21 = cut(P(0), d20, lit(0,0,true));                            // A1 | A2
  const d22 = cut(P(3), H(2,3,2), lit(3,2,true));
  const d23 = cut(P(2), d22, lit(2,2,true));                            // B0 | B1

  // Final 6 tree steps!
  const d24 = cut(d16, d8, nB(0));                                      // ~A2 | A1
  const d25 = cut(d24, d21, nA(2));                                     // A1
  const d26 = cut(d6, d14, nA(2));                                      // ~B0 | B1
  const d27 = cut(d26, d23, nB(0));                                     // B1
  const d28 = cut(d19, d25, nA(1));                                     // ~B1
  const d29 = cut(d28, d27, nB(1));                                     // EMPTY

  const len = verifyProof(steps);
  console.log(`VERIFIED PROOF OF LENGTH ${len}!!`);
  return steps;
}

build51();

// Now test: can we derive {~A2|B0, ~A2|B1} from {P2, P3, H23_0, H23_1, ~A2|~x22, ~A2|~x32} in <= 5 steps,
// OR derive {~A2|B0, ~A2|B1, B0|B1} from {P2, P3, H23_0, H23_1, H23_2, ~A2|~x22, ~A2|~x32} in <= 7 steps?!
// Wait: let's check using a clean 7-var Res(2) engine! (Vars: 0:x20, 1:x21, 2:x22, 3:x30, 4:x31, 5:x32, 6:A2 — where ~A2 is treated as a 2-term that CANNOT be combined in andIntro!)
function checkModule1() {
  // Variables 0..5 are normal 1-lits; var 6 is ~A2 (only appears as literal ~A2 = 12, cannot be andIntro'd with anything).
  // Wait: actually A2 doesn't even appear positively in Module 1! ~A2 is just a fixed tag!
  // Let's check exact minimum steps to derive {~A2|x20|x30, ~A2|x21|x31} from:
  //   0: x20|x21|x22
  //   1: x30|x31|x32
  //   2: ~x20|~x30
  //   3: ~x21|~x31
  //   4: ~A2|~x22
  //   5: ~A2|~x32
  // Notice: in Module 1, x22 ONLY appears in P2 and ~A2|~x22; x32 ONLY appears in P3 and ~A2|~x32!
  // WAIT A SECOND!!
  // If you resolve P2 with ~A2|~x22 -> ~A2|x20|x21, and P3 with ~A2|~x32 -> ~A2|x30|x31,
  // then x22 and x32 are COMPLETELY GONE!
  // Is there ANY way to eliminate x22 and x32 WITHOUT doing those two steps?
  // Wait: what if you add H23_2 (~x22|~x32) and also want B0|B1 = x20|x21|x30|x31?!
  // Look! In the 7-axiom module:
  //   0: P2 = x20|x21|x22
  //   1: P3 = x30|x31|x32
  //   2: H0 = ~x20|~x30
  //   3: H1 = ~x21|~x31
  //   4: H2 = ~x22|~x32
  //   5: Q2 = ~A2|~x22
  //   6: Q3 = ~A2|~x32
  // WAIT A SECOND!!
  // Look at {P2, P3, H0, H1, H2, Q2, Q3} -> targets:
  //   T1 = ~A2 | x20 | x30
  //   T2 = ~A2 | x21 | x31
  //   T3 = x20 | x21 | x30 | x31
  // Can we get T1, T2, T3 in 7 steps instead of 8?!
  // Let's check ALL ways!
  // First, check the 3-step trick: what if we combine P2 and P3 with H0 FIRST (before eliminating x22, x32)!!
  // OH!! WAIT A SECOND!! STOP EVERYTHING!!
  // TRY COMBINING P2 AND P3 WITH H0 AND H1 FIRST!!
  //   s1 = P2 + H0 -> x21 | x22 | ~x30
  //   s2 = P3 + s1 -> x21 | x22 | x31 | x32  (= B1 | B2!!)
  //   s3 = P2 + H1 -> x20 | x22 | ~x31
  //   s4 = P3 + s3 -> x20 | x22 | x30 | x32  (= B0 | B2!!)
  //   s5 = P2 + H2 -> x20 | x21 | ~x32
  //   s6 = P3 + s5 -> x20 | x21 | x30 | x31  (= B0 | B1!!)
  //   s7 = andIntro(Q2, Q3) -> ~A2 | ~B2
  //   s8 = cut(s7, s2) -> ~A2 | B1
  //   s9 = cut(s7, s4) -> ~A2 | B0
  // That's 9 steps (worse than 8!).
  // What about using andIntro on P2 and P3, or on H0 and H1?!
  // Let's run a breadth-first search of depth 5 on {P2, P3, H0, H1, H2, Q2, Q3} just to be 100% sure!
  const numV = 7; // 0..5: x20,x21,x22,x30,x31,x32; 6: A2
  const numL = 14;
  const tLits = [];
  const pairMap = new Int32Array(numL * numL).fill(-1);
  for (let l = 0; l < numL; l++) { tLits.push([l]); pairMap[l*numL+l] = l; }
  for (let a = 0; a < 12; a++) for (let b = a+1; b < 12; b++) {
    const id = tLits.length; tLits.push([a,b]); pairMap[a*numL+b] = id; pairMap[b*numL+a] = id;
  }
  const L = (v, s) => v*2 + s;
  const nA2 = L(6, 0);
  const cL = a => [...new Set(a)].sort((x,y)=>x-y);
  const kL = a => a.join('.');
  const axs = [
    cL([L(0,1), L(1,1), L(2,1)]), // P2
    cL([L(3,1), L(4,1), L(5,1)]), // P3
    cL([L(0,0), L(3,0)]),         // H0
    cL([L(1,0), L(4,0)]),         // H1
    cL([L(2,0), L(5,0)]),         // H2
    cL([nA2, L(2,0)]),            // Q2
    cL([nA2, L(5,0)]),            // Q3
  ];
  const T1 = kL(cL([nA2, L(0,1), L(3,1)]));
  const T2 = kL(cL([nA2, L(1,1), L(4,1)]));
  const T3 = kL(cL([L(0,1), L(1,1), L(3,1), L(4,1)]));
  console.log('Module 1 targets:', T1, T2, T3);

  // Check if T1, T2 alone can be derived in <= 5 steps from axs[0..3, 5..6] (excluding H2)!
  // Remember: in {P2, P3, H0, H1, Q2, Q3}, there are 6 axioms, 2 targets T1, T2.
  // Any derivation of T1 needs P2, P3, H1, Q2, Q3 (5 axioms -> at least 4 binary steps!).
  // Any derivation of T2 needs P2, P3, H0, Q2, Q3 (5 axioms -> at least 4 binary steps!).
  // Together, can we get BOTH T1 and T2 in 5 steps?
  // Wait: if we get BOTH in 5 steps, only 1 step can be outside their intersection!
  // That means T1 and T2 must SHARE 3 derived steps!
  // Let's check ALL lines derivable in 1, 2, 3 steps from {P2, P3, H0, H1, Q2, Q3} that don't use H0 or H1!
  // Wait: the 4 axioms in the intersection are ONLY {P2, P3, Q2, Q3}!!
  // From {P2, P3, Q2, Q3} (4 axioms!), ANY derivation of BOTH T1 and T2 can ONLY share lines derived from {P2, P3, Q2, Q3}!
  // Let's enumerate ALL Res(2) lines derivable from {P2, P3, Q2, Q3} in <= 3 steps!
  const subAx = [axs[0], axs[1], axs[5], axs[6]]; // P2, P3, Q2, Q3
  function stepAll(pool) {
    const out = new Map();
    for (const [k, v] of pool) out.set(k, v);
    const arr = [...pool.values()];
    for (let i = 0; i < arr.length; i++) {
      for (let j = 0; j < arr.length; j++) {
        // cut
        for (const t of arr[i]) {
          if (t === nA2) continue;
          const negs = tLits[t].map(x => x^1);
          if (negs.every(nt => arr[j].includes(nt))) {
            const r = cL([...arr[i].filter(x=>x!==t), ...arr[j].filter(x=>!negs.includes(x))]);
            if (r.length <= 5) { const k = kL(r); if (!out.has(k)) out.set(k, r); }
          }
        }
        // andIntro
        if (i < j) {
          for (const t1 of arr[i]) for (const t2 of arr[j]) {
            if (t1 === nA2 || t2 === nA2) continue;
            const m = [...new Set([...tLits[t1], ...tLits[t2]])].sort((a,b)=>a-b);
            if (m.length > 2) continue;
            if (m.length === 2 && (m[0]^1) === m[1]) continue;
            const u = m.length === 1 ? m[0] : pairMap[m[0]*numL+m[1]];
            const r = cL([...arr[i].filter(x=>x!==t1), ...arr[j].filter(x=>x!==t2), u]);
            if (r.length <= 5) { const k = kL(r); if (!out.has(k)) out.set(k, r); }
          }
        }
      }
    }
    return out;
  }
  let pool = new Map(subAx.map(a => [kL(a), a]));
  const names = ['x20','x21','x22','x30','x31','x32','A2'];
  const sL = L => L.map(t => tLits[t].map(l => (l&1?'':'~')+names[l>>1]).join('&')).join(' | ');
  for (let d = 1; d <= 2; d++) {
    pool = stepAll(pool);
    console.log(`From {P2,P3,Q2,Q3} depth ${d}: ${pool.size} lines`);
  }
  // Check if ANY single line L in pool can combine with H0 -> T2 (in 1 step) AND with H1 -> T1 (in 1 step)!
  let foundShortcut = false;
  for (const [k, L] of pool) {
    // Check if L + H0 -> T2 in 1 step?
    // Wait: cut(L, H0) or cut(H0, L)
    let hit0 = false, hit1 = false;
    for (const [A, B] of [[L, axs[2]], [axs[2], L]]) {
      for (const t of A) {
        if (t === nA2) continue;
        const negs = tLits[t].map(x => x^1);
        if (negs.every(nt => B.includes(nt))) {
          const r = cL([...A.filter(x=>x!==t), ...B.filter(x=>!negs.includes(x))]);
          if (kL(r) === T2) hit0 = true;
        }
      }
    }
    for (const [A, B] of [[L, axs[3]], [axs[3], L]]) {
      for (const t of A) {
        if (t === nA2) continue;
        const negs = tLits[t].map(x => x^1);
        if (negs.every(nt => B.includes(nt))) {
          const r = cL([...A.filter(x=>x!==t), ...B.filter(x=>!negs.includes(x))]);
          if (kL(r) === T1) hit1 = true;
        }
      }
    }
    if (hit0 || hit1) {
      console.log(`  Candidate L (hit0=${hit0}, hit1=${hit1}): ${sL(L)}`);
      if (hit0 && hit1) foundShortcut = true;
    }
  }
  console.log('Found 1-line shortcut for BOTH T1 and T2?', foundShortcut);
}

checkModule1();
