import Mathlib

/-!
# Definitions and headline statements

* `Esign f`: expectation over independent uniform random signs, i.e. the average of `f` over all
  `2^n` sign vectors `ε : Fin n → Bool` (`true ↦ +1`, `false ↦ -1`).
* `rsum a ε = Σ_i ε_i a_i`, the Rademacher sum.
* `hinge u = (|u| - 3)_+`.
* `hdist`, `avgDist`, `subcube` for the Hamming-distance corollary.
-/

open Finset

namespace Hamming

/-- the sign `±1` of a Boolean (`true ↦ 1`, `false ↦ -1`) -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- the Rademacher sum `Σ_i ε_i a_i` -/
def rsum {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ := ∑ i, sgn (ε i) * a i

/-- expectation over independent uniform signs: the average over all `2^n` sign vectors -/
noncomputable def Esign {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (∑ ε, f ε) / 2 ^ n

/-- `h(u) = (|u| - 3)_+` -/
noncomputable def hinge (u : ℝ) : ℝ := max (|u| - 3) 0

/-- the statement of the Fang–Huang conjecture (inequality part) -/
def FHIneq : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) → ∑ i, a i ^ 2 = 4 →
    Esign (fun ε => hinge (rsum a ε)) ≤ 1 / 8

/-- the equality case of the Fang–Huang conjecture -/
def FHEq : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) → ∑ i, a i ^ 2 = 4 →
    (Esign (fun ε => hinge (rsum a ε)) = 1 / 8 ↔
      ∃ S : Finset (Fin n), S.card = 4 ∧ (∀ i ∈ S, |a i| = 1) ∧ ∀ i ∉ S, a i = 0)

/-- Hamming distance on `{0,1}^n` (encoded as `Fin n → Bool`) -/
def hdist {n : ℕ} (x y : Fin n → Bool) : ℕ := (univ.filter fun i => x i ≠ y i).card

/-- average pairwise Hamming distance (over ordered pairs, with repetition, as in the paper) -/
noncomputable def avgDist {n : ℕ} (F : Finset (Fin n → Bool)) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, (hdist x y : ℝ)) / (F.card : ℝ) ^ 2

/-- the subcube obtained by fixing the coordinates in `S` to the values of `b` -/
def subcube {n : ℕ} (S : Finset (Fin n)) (b : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ i ∈ S, x i = b i

end Hamming
