// Improved 3^12 DP + DAG-sharing extraction + multi-weight Q/S exploration on PHP(4,3)
import {
  lit, neg, litStr, makeTerm, canonLine, lineKey, lineStr,
  phpAxioms, applyAndIntro, applyAndElim, applyCut, verifyProof
} from './sim.mjs';

const N = 12;
const pow3 = [1];
for (let i = 0; i <= N; i++) pow3.push(pow3[i] * 3);
const NUM_STATES = pow3[N];

const fals = new Int8Array(NUM_STATES).fill(-1);
const digits = new Uint8Array(N);
for (let s = 0; s < NUM_STATES; s++) {
  let tmp = s;
  for (let i = 0; i < N; i++) { digits[i] = tmp % 3; tmp = (tmp - digits[i]) / 3; }
  let hit = -1;
  for (let p = 0; p < 4; p++) {
    if (digits[p*3] === 2 && digits[p*3+1] === 2 && digits[p*3+2] === 2) { hit = p; break; }
  }
  if (hit === -1) {
    let ci = 4;
    outer: for (let h = 0; h < 3; h++) {
      for (let p1 = 0; p1 < 4; p1++) {
        const d1 = digits[p1*3+h];
        for (let p2 = p1 + 1; p2 < 4; p2++) {
          if (d1 === 1 && digits[p2*3+h] === 1) { hit = ci; break outer; }
          ci++;
        }
      }
    }
  }
  fals[s] = hit;
}

const parts = [
  [0, 1, 2, 3],
  [0, 2, 1, 3],
  [0, 3, 1, 2],
];
const qTriples = [];
for (let p3 = 0; p3 < 4; p3++) {
  const others = [0,1,2,3].filter(x => x !== p3);
  qTriples.push([p3, others[0], others[1]]);
  qTriples.push([p3, others[0], others[2]]);
  qTriples.push([p3, others[1], others[2]]);
}

// Compute weighted DP where:
//   single var branch costs wV (e.g. 10)
//   Q-jump costs wQ (e.g. 10..15)
//   S-super-branch at hole h costs wS[h] (e.g. 20..35, can disable S at some holes!)
function computeWeightedDP(wV, wQ, wSByHole, allowedParts, allowedQ) {
  const dp = new Uint16Array(NUM_STATES).fill(60000);
  for (let s = NUM_STATES - 1; s >= 0; s--) {
    if (fals[s] !== -1) { dp[s] = 0; continue; }
    let tmp = s;
    for (let i = 0; i < N; i++) { digits[i] = tmp % 3; tmp = (tmp - digits[i]) / 3; }

    let best = 60000;
    for (let i = 0; i < N; i++) {
      if (digits[i] === 0) {
        const c = dp[s + pow3[i]] + dp[s + 2 * pow3[i]] + wV;
        if (c < best) best = c;
      }
    }
    if (wQ < 60000) {
      for (let h = 0; h < 3; h++) {
        for (let qi = 0; qi < allowedQ.length; qi++) {
          const [p3, p1, p2] = allowedQ[qi];
          const v3 = p3*3+h, v1 = p1*3+h, v2 = p2*3+h;
          if (digits[v3] === 1 && digits[v1] === 0 && digits[v2] === 0) {
            const c = dp[s + 2*pow3[v1] + 2*pow3[v2]] + wQ;
            if (c < best) best = c;
          }
        }
      }
    }
    for (let h = 0; h < 3; h++) {
      const wS = wSByHole[h];
      if (wS >= 60000) continue;
      for (let pi = 0; pi < allowedParts.length; pi++) {
        const [a, b, c, d] = allowedParts[pi];
        const va = a*3+h, vb = b*3+h, vc = c*3+h, vd = d*3+h;
        if (digits[va] === 0 && digits[vb] === 0 && digits[vc] === 0 && digits[vd] === 0) {
          const cost = dp[s + 2*pow3[va] + 2*pow3[vb]] + dp[s + 2*pow3[vc] + 2*pow3[vd]] + wS;
          if (cost < best) best = cost;
        }
      }
    }
    dp[s] = best;
  }
  return dp;
}

// Extract proof with MEMOIZATION on states `s` (to maximize DAG sharing!!)
function extractDAG(dp, wV, wQ, wSByHole, allowedParts, allowedQ, slack, memoStates) {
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
  const H = (p1, p2, h) => {
    const a = Math.min(p1, p2), b = Math.max(p1, p2);
    return idx.get(lineKey(canonLine([lit(a,h,false), lit(b,h,false)])));
  };
  function cut(cId, dId, t) {
    const L = applyCut(steps[cId].line, steps[dId].line, t);
    if (!L) throw new Error('Bad cut');
    return add({ rule: 'cut', c: cId, d: dId, t, line: L });
  }
  function andI(cId, dId, t1, t2) {
    const L = applyAndIntro(steps[cId].line, steps[dId].line, t1, t2);
    if (!L) throw new Error('Bad andI');
    return add({ rule: 'andIntro', c: cId, d: dId, t1, t2, line: L });
  }
  function getQ(p3, p1, p2, h) {
    const a = Math.min(p1, p2), b = Math.max(p1, p2);
    return andI(H(p3, a, h), H(p3, b, h), lit(a, h, false), lit(b, h, false));
  }
  function getS(a, b, c, d, h) {
    const q1Key = lineKey(canonLine([lit(c,h,false), makeTerm([lit(a,h,false), lit(b,h,false)])]));
    const q2Key = lineKey(canonLine([lit(d,h,false), makeTerm([lit(a,h,false), lit(b,h,false)])]));
    const q3Key = lineKey(canonLine([lit(a,h,false), makeTerm([lit(c,h,false), lit(d,h,false)])]));
    const q4Key = lineKey(canonLine([lit(b,h,false), makeTerm([lit(c,h,false), lit(d,h,false)])]));
    const c1 = (idx.has(q1Key)?1:0) + (idx.has(q2Key)?1:0);
    const c2 = (idx.has(q3Key)?1:0) + (idx.has(q4Key)?1:0);
    if (c1 > c2 || (c1 === c2 && Math.random() < 0.5)) {
      const q1 = getQ(c, a, b, h);
      const q2 = getQ(d, a, b, h);
      return andI(q1, q2, lit(c, h, false), lit(d, h, false));
    } else {
      const q3 = getQ(a, c, d, h);
      const q4 = getQ(b, c, d, h);
      return andI(q3, q4, lit(a, h, false), lit(b, h, false));
    }
  }

  // Check if any already-derived line is falsified by state s!
  function findDerivedFalsified(dig) {
    // Only check derived lines (id >= 22)
    for (let id = steps.length - 1; id >= 22; id--) {
      const L = steps[id].line;
      let allFals = true;
      for (const t of L) {
        // term is falsified iff at least one literal of t is false in dig
        // Wait: in dig, 1=true, 2=false, 0=undef.
        // lit = v*2 + sign. Lit is FALSE iff (sign===1 && dig[v]===2) || (sign===0 && dig[v]===1).
        let termFals = false;
        if (t < 24) {
          const v = t >> 1, sign = t & 1;
          if ((sign === 1 && dig[v] === 2) || (sign === 0 && dig[v] === 1)) termFals = true;
        } else {
          // 2-term: check sim's termLits? Faster: skip or check!
          // Actually we can check!
          allFals = false; break;
        }
        if (!termFals) { allFals = false; break; }
      }
      if (allFals) return id;
    }
    return -1;
  }

  const stateCache = new Map();

  function solve(s) {
    if (memoStates && stateCache.has(s)) return stateCache.get(s);

    const dig = new Uint8Array(N);
    let tmp = s;
    for (let i = 0; i < N; i++) { dig[i] = tmp % 3; tmp = (tmp - dig[i]) / 3; }

    if (fals[s] !== -1) {
      const fl = [];
      for (let p = 0; p < 4; p++) {
        if (dig[p*3] === 2 && dig[p*3+1] === 2 && dig[p*3+2] === 2) fl.push(P(p));
      }
      for (let h = 0; h < 3; h++) {
        for (let p1 = 0; p1 < 4; p1++) if (dig[p1*3+h] === 1) {
          for (let p2 = p1+1; p2 < 4; p2++) if (dig[p2*3+h] === 1) fl.push(H(p1,p2,h));
        }
      }
      const res = fl[Math.floor(Math.random() * fl.length)];
      if (memoStates) stateCache.set(s, res);
      return res;
    }

    // Reuse an already-derived clause falsified by s! (Huge DAG sharing!)
    if (memoStates) {
      const reused = findDerivedFalsified(dig);
      if (reused !== -1) {
        stateCache.set(s, reused);
        return reused;
      }
    }

    const cands = [];
    for (let i = 0; i < N; i++) {
      if (dig[i] === 0) {
        const c = dp[s + pow3[i]] + dp[s + 2 * pow3[i]] + wV;
        if (c <= dp[s] + slack) cands.push({ type: 'v', i });
      }
    }
    if (wQ < 60000) {
      for (let h = 0; h < 3; h++) {
        for (let qi = 0; qi < allowedQ.length; qi++) {
          const [p3, p1, p2] = allowedQ[qi];
          const v3 = p3*3+h, v1 = p1*3+h, v2 = p2*3+h;
          if (dig[v3] === 1 && dig[v1] === 0 && dig[v2] === 0) {
            const c = dp[s + 2*pow3[v1] + 2*pow3[v2]] + wQ;
            if (c <= dp[s] + slack) cands.push({ type: 'q', p3, p1, p2, h, v1, v2 });
          }
        }
      }
    }
    for (let h = 0; h < 3; h++) {
      const wS = wSByHole[h];
      if (wS >= 60000) continue;
      for (let pi = 0; pi < allowedParts.length; pi++) {
        const [a, b, c, d] = allowedParts[pi];
        const va = a*3+h, vb = b*3+h, vc = c*3+h, vd = d*3+h;
        if (dig[va] === 0 && dig[vb] === 0 && dig[vc] === 0 && dig[vd] === 0) {
          const cost = dp[s + 2*pow3[va] + 2*pow3[vb]] + dp[s + 2*pow3[vc] + 2*pow3[vd]] + wS;
          if (cost <= dp[s] + slack) cands.push({ type: 's', a, b, c, d, h, va, vb, vc, vd });
        }
      }
    }

    const pick = cands[Math.floor(Math.random() * cands.length)];
    let res;
    if (pick.type === 'v') {
      const p = Math.floor(pick.i / 3), h = pick.i % 3;
      const rT = solve(s + pow3[pick.i]);
      if (!steps[rT].line.includes(lit(p, h, false))) res = rT;
      else {
        const rF = solve(s + 2 * pow3[pick.i]);
        if (!steps[rF].line.includes(lit(p, h, true))) res = rF;
        else res = cut(rF, rT, lit(p, h, true));
      }
    } else if (pick.type === 'q') {
      const { p3, p1, p2, h, v1, v2 } = pick;
      const rFF = solve(s + 2*pow3[v1] + 2*pow3[v2]);
      const L = steps[rFF].line;
      const h1 = L.includes(lit(p1, h, true));
      const h2 = L.includes(lit(p2, h, true));
      if (!h1 && !h2) res = rFF;
      else if (h1 && !h2) res = cut(rFF, H(p3, p1, h), lit(p1, h, true));
      else if (!h1 && h2) res = cut(rFF, H(p3, p2, h), lit(p2, h, true));
      else {
        const qId = getQ(p3, p1, p2, h);
        res = cut(qId, rFF, makeTerm([lit(p1, h, false), lit(p2, h, false)]));
      }
    } else {
      const { a, b, c, d, h, va, vb, vc, vd } = pick;
      const r1 = solve(s + 2*pow3[va] + 2*pow3[vb]);
      const L1 = steps[r1].line;
      const ha = L1.includes(lit(a, h, true));
      const hb = L1.includes(lit(b, h, true));
      if (!ha && !hb) res = r1;
      else {
        const r2 = solve(s + 2*pow3[vc] + 2*pow3[vd]);
        const L2 = steps[r2].line;
        const hc = L2.includes(lit(c, h, true));
        const hd = L2.includes(lit(d, h, true));
        if (!hc && !hd) res = r2;
        else if (ha && hb && hc && hd) {
          const sId = getS(a, b, c, d, h);
          const mid = cut(sId, r1, makeTerm([lit(a, h, false), lit(b, h, false)]));
          res = cut(mid, r2, makeTerm([lit(c, h, false), lit(d, h, false)]));
        } else if (ha && hb) {
          const pOther = hc ? c : d;
          const qId = getQ(pOther, a, b, h);
          const mid = cut(qId, r1, makeTerm([lit(a, h, false), lit(b, h, false)]));
          res = cut(r2, mid, lit(pOther, h, true));
        } else if (hc && hd) {
          const pOther = ha ? a : b;
          const qId = getQ(pOther, c, d, h);
          const mid = cut(qId, r2, makeTerm([lit(c, h, false), lit(d, h, false)]));
          res = cut(r1, mid, lit(pOther, h, true));
        } else {
          const pL = ha ? a : b;
          const pR = hc ? c : d;
          const mid = cut(r1, H(pL, pR, h), lit(pL, h, true));
          res = cut(r2, mid, lit(pR, h, true));
        }
      }
    }
    if (memoStates) stateCache.set(s, res);
    return res;
  }

  const root = solve(0);
  const used = new Set();
  const st = [root];
  while (st.length) {
    const id = st.pop();
    if (used.has(id)) continue;
    used.add(id);
    const s = steps[id];
    if (s.rule === 'cut' || s.rule === 'andIntro') st.push(s.c, s.d);
  }
  const usedSorted = [...used].sort((a,b) => a - b);
  const remap = new Map();
  const pruned = [];
  for (const oldId of usedSorted) {
    remap.set(oldId, pruned.length);
    const s = { ...steps[oldId] };
    if (s.c !== undefined) s.c = remap.get(s.c);
    if (s.d !== undefined) s.d = remap.get(s.d);
    pruned.push(s);
  }
  return pruned;
}

const configs = [
  { name: 'allS_fixed_20', wV: 10, wQ: 10, wS: [20,20,20], parts: [parts[0]], Q: [[2,0,1],[3,0,1],[0,2,3],[1,2,3]], trials: 1500, slack: 20 },
  { name: 'allS_fixed_25', wV: 10, wQ: 12, wS: [25,25,25], parts: [parts[0]], Q: [[2,0,1],[3,0,1],[0,2,3],[1,2,3]], trials: 1500, slack: 20 },
  { name: 'twoS_fixed',    wV: 10, wQ: 10, wS: [20,20,60000], parts: [parts[0]], Q: [[2,0,1],[3,0,1],[0,2,3],[1,2,3]], trials: 1500, slack: 20 },
  { name: 'oneS_fixed',    wV: 10, wQ: 10, wS: [20,60000,60000], parts: [parts[0]], Q: [[2,0,1],[3,0,1],[0,2,3],[1,2,3]], trials: 1500, slack: 20 },
  { name: 'onlyQ_all',     wV: 10, wQ: 10, wS: [60000,60000,60000], parts: [], Q: qTriples, trials: 2000, slack: 20 },
  { name: 'allS_allP_25',  wV: 10, wQ: 12, wS: [25,25,25], parts: parts, Q: qTriples, trials: 2000, slack: 20 },
  { name: 'allS_allP_30',  wV: 10, wQ: 14, wS: [30,30,30], parts: parts, Q: qTriples, trials: 2000, slack: 20 },
];

let globalBest = 999;
let globalProof = null;
for (const cfg of configs) {
  const dp = computeWeightedDP(cfg.wV, cfg.wQ, cfg.wS, cfg.parts, cfg.Q);
  let best = 999;
  for (let t = 0; t < cfg.trials; t++) {
    const sl = t < cfg.trials * 0.3 ? 0 : (t < cfg.trials * 0.7 ? 10 : cfg.slack);
    const pr = extractDAG(dp, cfg.wV, cfg.wQ, cfg.wS, cfg.parts, cfg.Q, sl, t % 2 === 0);
    if (pr.length < best) {
      best = verifyProof(pr);
      if (best < globalBest) {
        globalBest = best;
        globalProof = pr;
        console.log(`*** NEW GLOBAL BEST (${cfg.name} t=${t} sl=${sl}): ${globalBest} lines! ***`);
      }
    }
  }
  console.log(`Config ${cfg.name}: dp[0]=${dp[0]}, best=${best}`);
}

if (globalProof) {
  console.log(`\n=== GLOBAL BEST: ${globalProof.length} lines ===`);
  globalProof.forEach((s, i) => {
    if (i >= 22) console.log(`  ${i}: [${s.rule} ${s.c ?? ''},${s.d ?? ''}] ${lineStr(s.line)}`);
  });
}
