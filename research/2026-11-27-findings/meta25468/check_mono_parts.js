'use strict';

// Deep constructive + beam/live-set search for L-meta-25467 (Monotone2 size <= 14 for A = 32435687)!
// Wait: let's check ALL ways to build A in <= 14 monotone gates!
// Insight 1: Look at A's 6 zeros: (0,3), (0,4), (1,4), (2,2), (3,1), (4,0).
// Notice A is a 5x5 matrix where:
//   - Removing row 0 and col 4 leaves {1,2,3,4} x {0,1,2,3}:
//     row 1 = all 1s, col 3 = all 1s, rest = 3x3 crown!
//   - Wait: what if we pair rows and columns DIFFERENTLY at the bottom layer?!
//     Let's check ALL possible 4-pairings (4 OR gates) or 5-pairings (5 OR gates) of {r0..r4, c0..c4}
//     that stay MONOTONE-CONSISTENT with A!
//     HOLD ON!! WHAT A BRILLIANT IDEA!!
//     Suppose the bottom layer merges some pairs (r_i | c_j) or (r_i | r_j) or (c_i | c_j)!
//     Wait: can we merge ANY 2 inputs with OR (or AND) without losing monotonicity of A?!
//     Let's check EVERY pair (w_a | w_b) among the 10 inputs!!

const MASK = (1 << 25) - 1;
const TARGET = 32435687;

const INPUTS = [];
const NAMES = [];
for (let u = 0; u < 5; u++) {
  let m = 0;
  for (let v = 0; v < 5; v++) m |= 1 << (5 * u + v);
  INPUTS.push(m); NAMES.push(`r${u}`);
}
for (let v = 0; v < 5; v++) {
  let m = 0;
  for (let u = 0; u < 5; u++) m |= 1 << (5 * u + v);
  INPUTS.push(m); NAMES.push(`c${v}`);
}

function isMonoConsistent(wires) {
  const k = wires.length;
  const ones = [], zeros = [];
  for (let p = 0; p < 25; p++) {
    let pat = 0;
    for (let i = 0; i < k; i++) if ((wires[i] >>> p) & 1) pat |= 1 << i;
    if ((TARGET >>> p) & 1) ones.push(pat);
    else zeros.push(pat);
  }
  for (const o of ones) {
    for (const z of zeros) {
      if ((o & z) === o) return false;
    }
  }
  return true;
}

console.log('=== Checking ALL single OR merges (w_i | w_j) that preserve monotonicity ===');
const goodMerges = [];
for (let i = 0; i < 10; i++) {
  for (let j = i + 1; j < 10; j++) {
    const rem = [];
    for (let t = 0; t < 10; t++) if (t !== i && t !== j) rem.push(INPUTS[t]);
    rem.push(INPUTS[i] | INPUTS[j]);
    if (isMonoConsistent(rem)) {
      goodMerges.push([i, j, `${NAMES[i]}|${NAMES[j]}`]);
    }
  }
}
console.log('Good single OR merges:', goodMerges.map(x => x[2]));

// WAIT A SECOND!
// Can we merge a TRIPLE of inputs (e.g. r0 | c3 | c4? No, (1,3)=1 vs (0,3)=0)
// Let's check ALL partitions of the 10 inputs into groups (each group OR'd together) that preserve monotonicity!!
//Wait: merging k inputs into 1 group costs (k-1) OR gates, reducing 10 inputs to G groups (cost = 10 - G OR gates)!
// Let's check EVERY valid partition into <= 6 groups!!
// Specifically, we know the ONLY pairs that can be in the same group are pairs (i, j) such that
// no zero has i or j while a one has the other in a conflicting way — wait: a partition is valid iff isMonoConsistent(groupOrs) is true!
// Since goodMerges is tiny, every valid group must be a CLIQUE in the goodMerges graph!!
console.log('\n=== Finding ALL maximal monotone-consistent OR-partitions of the 10 inputs ===');
const adj = Array.from({ length: 10 }, () => new Set());
for (const [i, j] of goodMerges) { adj[i].add(j); adj[j].add(i); }

// Find all cliques of size >= 2 in adj
const cliques = [];
function findCliques(start, cur) {
  if (cur.length >= 2) cliques.push([...cur]);
  for (let v = start; v < 10; v++) {
    if (cur.every(u => adj[u].has(v))) {
      cur.push(v);
      findCliques(v + 1, cur);
      cur.pop();
    }
  }
}
findCliques(0, []);
console.log('Cliques in goodMerges:', cliques.map(c => c.map(x => NAMES[x]).join('|')));

// Check ALL sets of disjoint cliques whose combined OR-partition is mono-consistent!
const validParts = [];
function searchParts(idx, usedMask, groups) {
  if (groups.length > 0) {
    const wires = [];
    for (let i = 0; i < 10; i++) if (!((usedMask >> i) & 1)) wires.push(INPUTS[i]);
    for (const g of groups) {
      let m = 0;
      for (const i of g) m |= INPUTS[i];
      wires.push(m);
    }
    if (!isMonoConsistent(wires)) return;
    if (wires.length <= 6) {
      validParts.push({
        numGroups: wires.length,
        orCost: 10 - wires.length,
        groups: groups.map(g => g.map(x => NAMES[x]).join('|')),
        singles: [...Array(10).keys()].filter(i => !((usedMask >> i) & 1)).map(i => NAMES[i]),
        wires
      });
    }
  }
  for (let k = idx; k < cliques.length; k++) {
    let cm = 0;
    for (const v of cliques[k]) cm |= 1 << v;
    if ((usedMask & cm) === 0) {
      groups.push(cliques[k]);
      searchParts(k + 1, usedMask | cm, groups);
      groups.pop();
    }
  }
}
searchParts(0, 0, []);
console.log(`Found ${validParts.length} valid OR-partitions with <= 6 groups:`);
for (const p of validParts) {
  console.log(`  G=${p.numGroups} (orCost=${p.orCost}): groups=[${p.groups.join(', ')}] singles=[${p.singles.join(', ')}]`);
}
