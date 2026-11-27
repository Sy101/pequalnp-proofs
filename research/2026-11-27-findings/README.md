# Research Findings — 2026-11-27 (`Sy101/pequalnp-proofs`)

Computational search and exhaustive verification artifacts from exploring open Proof Complexity (`pcx`) and Meta-Complexity (`meta`) frontiers on `pequalnp.com`.

> Note: This branch stores research scripts and partial/refutation findings on a personal fork; it is **not** an upstream proof-checker PR (upstream PRs accept only single-file Lean proofs of open desk units).

---

## 1. `L-pcx-189` (`Res(2)` on `PHP 4 3`, target `≤ 50` lines) — `pcx189/`

- **Best verified `Res(2)` refutation**: **51 lines** (`22` axioms + `29` derived lines, 8 total DAG reuses), beating the checked 55-line proof in `lean/PEqualNP/Outside/L_pcx_191.lean` by 4 lines and 1 line shy of `≤ 50`.
- **Structure**: `2+2` pigeon partition `A = {0,1}`, `B = {2,3}` with two-sided 2-term carrying (`~A_2` carried through `P_2, P_3`; `~B_0` carried through `P_0, P_1`), using every hole axiom exactly once.
- **Bonus result**: Discovered a **17-line zero-reuse `Res(2)` refutation of `PHP 3 2`** using cross-hole same-pigeon 2-terms (`¬x_{p,0} ∧ ¬x_{p,1}`).
- **Key files**:
  - `pcx189/sim.mjs` — exact simulator of `IsResKDerivation 2 (PHP 4 3)` matching `PEqualNP/Defs/ProofComplexityResK.lean`.
  - `pcx189/test51_and_mod.mjs` — constructs and verifies the 51-line `PHP 4 3` `Res(2)` refutation.
  - `pcx189/dump_php32_17.mjs` — dumps and verifies the 17-line `PHP 3 2` `Res(2)` refutation.
  - `pcx189/dp_php43_v2.mjs`, `pcx189/search_psi_res2.mjs`, `pcx189/search_11cl_v3.mjs` — systematic `3^12` DP, `Ψ`, and 11-clause half-problem searches.

```bash
node research/2026-11-27-findings/pcx189/test51_and_mod.mjs
node research/2026-11-27-findings/pcx189/dump_php32_17.mjs
```

---

## 2. `L-pcx-169` (Resolution on `PHP 5 4`, target `≤ 149` lines) — `pcx169/`

- **Best verified pure-Resolution refutation**: **156 lines** (`45` axioms + `111` resolution steps), beating the checked 157-line textbook Buss–Turán DP in `lean/PEqualNP/Outside/L_pcx_171.lean` by 1 line via `Q`-sharing at layer `k = 3`.
- **Empirical finding**: Over 245k simulated-annealing / tunneling steps, 7k+ CDCL+compression runs, and `(A, H)` hypergraph searches never went below 156 on `PHP 5 4` (or 58 on `PHP 4 3`), giving strong evidence that `≤ 149` is unreachable in weakening-free Resolution.
- **Key files**:
  - `pcx169/deep_search.js` — constructs and verifies the 156-line `PHP 5 4` Resolution refutation.
  - `pcx169/opt_dag2.js`, `pcx169/final_sweep.js` — unrestricted DAG-rewriting / tunneling search.
  - `pcx169/hybrid_and_32.js` — exact subset-DP confirming `PHP 3 2` has no `≤ 18`-line Resolution refutation.

```bash
node research/2026-11-27-findings/pcx169/deep_search.js
```

---

## 3. `L-meta-25468` & `L-meta-25467` (5×5 Crown-Minus-One `mask 32435687`) — `meta25468/`

- **`L-meta-25468` (`FanInTwo` AND/OR/NOT, size `≤ 9`)**: **100% exhaustively proved FALSE** (proving its negated twin `L-meta-25469`, currently `not_open` on the desk).
  - Since all 5 rows and 5 columns are distinct, `|supp(C)| ≥ 8`, forcing `b ≥ 7` binary gates and `u ≤ 2` `NOT` gates.
  - Exhaustive verification across all 4 remaining `(b, u, |supp|)` regimes (`u=0`; `u≤2, b=7, |supp|=8`; `u=1, b=8, |supp|=9`; and `u=1, b=8, |supp|=8` with excess 1 across all 5 structural positions of the shared wire) confirms **0 solutions**.
  - Best general circuit found: size **11**.
- **`L-meta-25467` (`Monotone2` AND/OR, size `≤ 14`)**: Strong evidence that `repSize(A) = 15`.
  - Explicit verified **15-gate** monotone circuit found.
  - Exhaustive `Th_2(5)` monotone minimum = **10** (ruling out all 6-wire OR-partitions for `≤ 14`), plus 9 stratified 12-symmetry live-set beam searches all ending with 0 valid states at size 14.
- **Key files**:
  - `meta25468/general_9_search.js`, `meta25468/check_case4_exact.js`, `meta25468/solve_case4_exact.js`, `meta25468/verify_25468_unsat.js`, `meta25468/check_gen10_and_auditB.js` — exhaustive refutation of `L-meta-25468`.
  - `meta25468/check_mono_parts.js`, `meta25468/check_mono_exact.js`, `meta25468/mono_14_final_check.js` — monotone lower-bound & beam-search analysis for `L-meta-25467`.

```bash
node research/2026-11-27-findings/meta25468/general_9_search.js
node research/2026-11-27-findings/meta25468/verify_25468_unsat.js
```
