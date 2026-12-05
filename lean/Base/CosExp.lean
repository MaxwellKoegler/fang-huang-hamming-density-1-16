import Mathlib

/-!
# Elementary cosine bounds (Lemma 3.3 of the paper)

`cos y ≤ exp(-y²/2)` on `[0, π/2]`, and `|cos x| ≤ exp(-δ²/2)` whenever `δ ≤ x ≤ π - δ`.
-/

open Real Set

namespace Hamming

lemma cos_le_exp_neg_sq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : cos y ≤ exp (-y ^ 2 / 2) := by
  rcases h1.lt_or_eq with h1 | rfl
  swap
  · rw [cos_pi_div_two]; positivity
  have hpos : ∀ x ∈ Icc 0 y, 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  let g : ℝ → ℝ := fun x => log (cos x) + x ^ 2 / 2
  have hder : ∀ x ∈ Icc 0 y, HasDerivAt g (-(sin x / cos x) + x) x := by
    intro x hx
    have h := ((hasDerivAt_cos x).log (hpos x hx).ne').add ((hasDerivAt_pow 2 x).div_const 2)
    convert h using 1
    push_cast; ring
  have anti : AntitoneOn g (Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hder x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hder x (Ioo_subset_Icc_self hx)).deriv, ← tan_eq_sin_div_cos]
      have := le_tan hx.1.le (by linarith [hx.2])
      linarith
  have := anti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [g, cos_zero, log_one] at this
  have hl : log (cos y) ≤ -y ^ 2 / 2 := by linarith
  calc cos y = exp (log (cos y)) := (exp_log (hpos y ⟨h0, le_rfl⟩)).symm
    _ ≤ exp (-y ^ 2 / 2) := exp_le_exp.2 hl

lemma abs_cos_le_exp {x δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ x) (h2 : x ≤ π - δ) :
    |cos x| ≤ exp (-δ ^ 2 / 2) := by
  have hδ2 : δ ≤ π / 2 := by linarith
  have hcd := cos_le_exp_neg_sq hδ hδ2
  rcases le_total x (π / 2) with h | h
  · have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    rw [abs_of_nonneg hc]
    exact (cos_le_cos_of_nonneg_of_le_pi hδ (by linarith) h1).trans hcd
  · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    rw [abs_of_nonpos hc, ← cos_pi_sub]
    exact (cos_le_cos_of_nonneg_of_le_pi hδ (by linarith) (by linarith)).trans hcd

end Hamming
