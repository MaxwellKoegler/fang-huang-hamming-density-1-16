# Lean formalization of the Fang–Huang density-1/16 theorem — STATUS

Paper: ~/research/hamming16/paper/main.tex (doi:10.5281/zenodo.24811372).
Toolchain: leanprover/lean4:v4.37.0-rc2 + Mathlib (lake project in this directory).

## Headline (2026-12-05): COMPLETE
`Base/Main.lean` proves, with no `sorry` and no user `axiom`:
- `Hamming.fang_huang : FHIneq` — for |a_i| ≤ 1, Σa_i² = 4: E(|Σ ε_i a_i| − 3)_+ ≤ 1/8.
- `Hamming.fang_huang_eq : FHEq` — equality iff exactly four |a_i| = 1 and the rest are 0.
- `Hamming.hamming_avgDist` — F ⊆ {0,1}^n, |F| = 2^(n−4), n ≥ 4 ⇒ avgDist F ≥ (n−4)/2.
- `Hamming.hamming_avgDist_eq_iff` — equality iff F is a codimension-4 subcube.

`#print axioms` (all four identical):
`[propext, Classical.choice, Quot.sound, checkAll_ok._native.native_decide.ax_1_1,
phiCheck_ok._native.native_decide.ax_1_1]`.
The two `native_decide` axioms are the DISCLOSED trust in Lean's compiler/evaluator for
- `HCert.checkAll_ok` (Base/Cert/Check.lean): middle-regime branch and bound, all 29·17·8·5 count
  vectors at threshold 3/2 (≈7.4 min single core, interpreted);
- `HCert.phiCheck_ok` (Base/Main.lean): Φ₅ > 0 and Φ₆ > 0 on [0,3] (bisection, ≈14 s).
Everything else, including full soundness of both checkers, is kernel-checked.

## Modules (all compile, no `sorry`, no `axiom`)
| module | content |
|---|---|
| Base/Defs.lean | `Esign`, `rsum`, `hinge`, `FHIneq`, `FHEq`, `hdist`, `avgDist`, `subcube` |
| Base/Rademacher.lean | linearity, cons/append splitting, E cos(tX)=Π cos, E X², mgf = Π cosh, symmetry, abs/perm invariance |
| Base/Majorant.lean | majorant principle: Φ ≥ 0 on [0,3] ⇒ 12 E h ≤ 4+c₀+Σ c_k p_k |
| Base/Hamming.lean | Hamming corollary + equality case from `FHIneq`/`FHEq` |
| Base/RegimeL.lean | regime L (4 coords carry ≥ 23/6), incl. equality characterisation |
| Base/CosExp.lean | cos y ≤ exp(-y²/2) on [0,π/2]; |cos x| ≤ exp(-δ²/2) on [δ,π-δ] |
| Base/RegimeS.lean | Gaussian regime (β ≤ 3/2) ⇒ E h < 1/8, given Φ₅ ≥ 0 |
| Base/Concave.lean | concavity lemma: log|cos(γ√b)| concave; Jensen upper and vertex lower bounds |
| Base/Cert/Compute.lean | executable rational checker (core Lean, `Rat`, outward rounding 2^-64) |
| Base/Cert/Prim.lean | soundness: rounding, intervals, Taylor cos/sin, cos over intervals, sqrt, pow, exp |
| Base/Cert/Cells.lean | Table-1 signs (24 cells); soundness of cell upper/lower bounds |
| Base/Cert/Pool.lean | soundness of pool upper (exp) / lower (vertex) bounds |
| Base/Cert/Box.lean | `termK`/`boxBound`/`bb` soundness, initial boxes, `middle_of_check` |
| Base/Cert/Check.lean | `checkAll_ok` (native_decide #1) |
| Base/Cert/PhiCheck.lean | Φ₅/Φ₆ positivity checker + soundness (`phi_pos_of_check`) |
| Base/Main.lean | `phiCheck_ok` (native_decide #2), regime split, headline theorems, `#print axioms` |

## Proof route (regime split in `Hamming.main_cases`)
- L: ∃ T, |T| = 4, Σ_T a² ≥ 23/6 → `regimeL` (≤ 1/8, equality ⇒ extremal).
- S: Σ_{|a_i|>1/2} a² ≤ 3/2 → `regimeS` (< 1/8) using Φ₅.
- M: otherwise → majorant with Φ₆; F(|a|) < 3/2 from the certificate (< 1/8).

## Deviations from the paper / paper issues
- No errors found in the paper.
- Regime L: the Hoeffding step is replaced by the exponential-Markov bound
  g(c) ≤ (s/c)·e^{−c²/2s} (elementary, slightly stronger); constants re-checked in Lean.
- Middle regime: the paper's explicit box list is NOT what is checked; an independent checker
  (cells by Jensen upper / vertex lower bounds, pool by exp / vertex bounds, adaptive bisection on
  class masses) verifies the same claim F < 3/2 for every count vector. So the paper's own tables
  are not formally audited, only the statement they support.
- Φ₅, Φ₆ minima on [0,3] are ≈ 0.0011 and ≈ 0.0020 (tight but certified).

## Reproduce
`export PATH=$HOME/.elan/bin:$PATH; lake build` (≈ 8 min of which ~7.4 min is `checkAll_ok`).
