# Lean formalization: what is verified and how

This folder is a Lean 4 + Mathlib proof of the main results of *The Fang–Huang conjecture and the average Hamming distance of sets of density 1/16* (Lean 4.37.0-rc2, Mathlib v4.37.0-rc2). Build it with `lake exe cache get && lake build`.

## The theorems (`Base/Main.lean`)

- `Hamming.fang_huang`: for every n and every a ∈ ℝⁿ with |aᵢ| ≤ 1 and Σ aᵢ² = 4, E(|Σ εᵢaᵢ| − 3)₊ ≤ 1/8, the expectation being the average over all 2ⁿ sign vectors.
- `Hamming.fang_huang_eq`: under the same hypotheses, equality holds exactly when four |aᵢ| equal 1 and the rest vanish.
- `Hamming.hamming_avgDist`: for n ≥ 4 and F ⊆ {0,1}ⁿ with |F| = 2ⁿ⁻⁴, the average distance of F (over ordered pairs, diagonal included) is at least (n − 4)/2.
- `Hamming.hamming_avgDist_eq_iff`: equality holds exactly when F is a subcube of codimension four.

The definitions are in `Base/Defs.lean`.

## What is trusted

`#print axioms` gives Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and two finite computations evaluated with `native_decide`, which relies on Lean's compiler:

- `HCert.checkAll_ok` (`Base/Cert/Check.lean`): the middle-regime certificate, about 7 minutes on one core;
- `HCert.phiCheck_ok` (`Base/Main.lean`): positivity of the majorants Φ₅ and Φ₆ on [0,3], about 15 seconds.

Both checkers are ordinary total functions, and their soundness (rounding, Taylor enclosures of cos and sin, the concavity bounds, the cell and pool bounds, the bisection) is proved in the kernel. Nothing uses `sorry`, and nothing adds an axiom.

## How the proof goes

The split is the paper's: a near-extremal regime (`Base/RegimeL.lean`), a Gaussian regime (`Base/RegimeS.lean`) and a middle regime (`Base/Cert/`). Two steps differ from the text:

- in the near-extremal regime, Hoeffding's inequality is replaced by an elementary exponential-Markov bound, with the constants re-checked in Lean;
- in the middle regime, the paper's box list isn't checked; instead a separate certificate (cells and pools in exact rational arithmetic, with adaptive bisection) proves the same inequality, F < 3/2, for every count vector.

The stability theorems and the Fourier corollary of the paper are not formalized.

## Modules

| Module | Content |
|---|---|
| `Base/Defs.lean` | definitions |
| `Base/Rademacher.lean` | facts about Rademacher sums |
| `Base/Majorant.lean` | the majorant principle |
| `Base/Hamming.lean` | the Hamming corollary from the inequality |
| `Base/RegimeL.lean`, `Base/RegimeS.lean` | the near-extremal and Gaussian regimes |
| `Base/CosExp.lean`, `Base/Concave.lean` | cosine bounds and the concavity lemma |
| `Base/Cert/*` | the middle-regime certificate and its soundness |
| `Base/Main.lean` | the regime split and the main theorems |
