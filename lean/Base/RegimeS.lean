import Base.Majorant
import Base.CosExp

/-!
# The Gaussian regime (Theorem 4.1 of the paper)

If the coordinates with `|a_i| > 1/2` carry variance at most `3/2`, then `E h(X) < 1/8`.
The positivity of the majorant `Φ₅` on `[0,3]` (Proposition 5.1(A)) is a hypothesis here; it is
discharged by the certified computation in `Base.PhiPos`.
-/

open Finset Real

namespace Hamming

/-- coefficients of `Φ₅` -/
noncomputable def c5 : ℕ → ℝ
  | 0 => -5823 / 2000
  | 1 => 1399 / 400
  | 2 => -1973 / 2500
  | 3 => 2969 / 10000
  | 4 => -153 / 1250
  | _ => 3 / 80

lemma cos_mul_abs (c x : ℝ) : cos (c * x) = cos (c * |x|) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [mul_neg, cos_neg]

lemma abs_prod_le_exp {n : ℕ} (f g : Fin n → ℝ) (I : Finset (Fin n)) (h1 : ∀ i, |f i| ≤ 1)
    (hI : ∀ i ∈ I, |f i| ≤ exp (g i)) : |∏ i, f i| ≤ exp (∑ i ∈ I, g i) := by
  rw [Finset.abs_prod, ← Finset.prod_mul_prod_compl I, exp_sum]
  have hA : ∏ i ∈ I, |f i| ≤ ∏ i ∈ I, exp (g i) :=
    Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hI
  have hB : ∏ i ∈ Iᶜ, |f i| ≤ 1 := Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => h1 i)
  calc (∏ i ∈ I, |f i|) * ∏ i ∈ Iᶜ, |f i| ≤ (∏ i ∈ I, exp (g i)) * 1 :=
        mul_le_mul hA hB (Finset.prod_nonneg fun i _ => abs_nonneg _)
          (Finset.prod_nonneg fun i _ => (exp_pos _).le)
    _ = _ := mul_one _

lemma exp_neg_le_of {x xlo v : ℝ} (N : ℕ) (hx : xlo ≤ x) (h0 : 0 ≤ xlo) (hv : 0 < v)
    (hsum : 1 / v ≤ ∑ j ∈ range N, xlo ^ j / (j.factorial : ℝ)) : exp (-x) ≤ v := by
  have h1 : 1 / v ≤ exp xlo := hsum.trans (sum_le_exp_of_nonneg h0 N)
  have h2 : exp xlo ≤ exp x := exp_le_exp.2 hx
  rw [exp_neg, inv_le_comm₀ (exp_pos _) hv]
  exact (by rw [inv_eq_one_div]; exact h1 : v⁻¹ ≤ exp xlo).trans h2

lemma pi_sq_gt : (98695877 : ℝ) / 10000000 < π ^ 2 := by
  have := pi_gt_d6
  nlinarith

lemma H1_le : exp (-(2 * π ^ 2 / 9)) ≤ 1117 / 10000 := by
  refine exp_neg_le_of (xlo := 2 * (98695877 / 10000000) / 9) 12 (by nlinarith [pi_sq_gt])
    (by norm_num) (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma H2_le : exp (-(5 * π ^ 2 / 9 * 1)) ≤ 42 / 10000 := by
  refine exp_neg_le_of (xlo := 5 * (98695877 / 10000000) / 9) 20 (by nlinarith [pi_sq_gt])
    (by norm_num) (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma H5_le : exp (-(5 * π ^ 2 / 36)) ≤ 2541 / 10000 := by
  refine exp_neg_le_of (xlo := 5 * (98695877 / 10000000) / 36) 12 (by nlinarith [pi_sq_gt])
    (by norm_num) (by norm_num) ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- **Theorem S** (Gaussian regime), assuming positivity of `Φ₅` on `[0,3]` -/
theorem regimeS (hPhi5 : ∀ u ∈ Set.Icc (0 : ℝ) 3, 0 ≤ Phi c5 5 u) {n : ℕ} (a : Fin n → ℝ)
    (h1 : ∀ i, |a i| ≤ 1) (hs : ∑ i, a i ^ 2 = 4)
    (hβ : ∑ i ∈ univ.filter (fun i => 1 / 2 < |a i|), a i ^ 2 ≤ 3 / 2) :
    Esign (fun ε => hinge (rsum a ε)) < 1 / 8 := by
  have hM := majorant c5 5 hPhi5 a hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hM
  set θ : Fin n → ℝ := fun i => π / 3 * |a i| with hθ
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => by positivity
  have hθ1 : ∀ i, θ i ≤ π / 3 := fun i => by
    have := h1 i; simp only [hθ]; nlinarith [pi_pos]
  have hpk : ∀ k : ℕ, pk k a = ∏ i, cos (k * θ i) := by
    intro k; unfold pk; refine prod_congr rfl fun i _ => ?_
    rw [cos_mul_abs]; simp only [hθ, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ k * (π / 3))]
    ring_nf
  have hsθ : ∑ i, θ i ^ 2 = π ^ 2 / 9 * 4 := by
    simp only [hθ, mul_pow, sq_abs, ← mul_sum, hs]; ring
  set I := univ.filter (fun i => ¬ (1 / 2 < |a i|)) with hI
  have hIs : 5 / 2 ≤ ∑ i ∈ I, a i ^ 2 := by
    have := Finset.sum_filter_add_sum_filter_not univ (fun i => 1 / 2 < |a i|) (fun i => a i ^ 2)
    rw [hs] at this; linarith
  have hIθ : π ^ 2 / 9 * (5 / 2) ≤ ∑ i ∈ I, θ i ^ 2 := by
    have : ∑ i ∈ I, θ i ^ 2 = π ^ 2 / 9 * ∑ i ∈ I, a i ^ 2 := by
      simp only [hθ, mul_pow, sq_abs, mul_sum]; ring_nf
    rw [this]; gcongr
  have hIθle : ∀ i ∈ I, θ i ≤ π / 6 := by
    intro i hi
    simp only [hI, mem_filter, not_lt, mem_univ, true_and] at hi
    simp only [hθ]; nlinarith [pi_pos]
  -- k = 1
  have p1 : pk 1 a ≤ exp (-(2 * π ^ 2 / 9)) := by
    rw [hpk]
    calc ∏ i, cos ((1:ℕ) * θ i) ≤ ∏ i, exp (-(θ i) ^ 2 / 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · exact cos_nonneg_of_mem_Icc ⟨by simp; linarith [hθ0 i, pi_pos], by
              simp; linarith [hθ1 i, pi_pos]⟩
          · simpa using cos_le_exp_neg_sq (hθ0 i) (by linarith [hθ1 i, pi_pos])
      _ = exp (-(2 * π ^ 2 / 9)) := by
          rw [← exp_sum]; congr 1
          rw [← sum_div, sum_neg_distrib, hsθ]; ring
  -- k ≥ 2: generic bound
  have pkb : ∀ (k : ℕ) (μ : ℝ), 0 ≤ μ → (∀ i ∈ I, |cos (k * θ i)| ≤ exp (-μ * θ i ^ 2)) →
      |pk k a| ≤ exp (-(μ * (π ^ 2 / 9 * (5 / 2)))) := by
    intro k μ hμ hb
    rw [hpk]
    refine (abs_prod_le_exp _ (fun i => -μ * θ i ^ 2) I (fun i => abs_cos_le_one _) hb).trans ?_
    apply exp_le_exp.2
    rw [← mul_sum]; nlinarith
  have hδ : ∀ i ∈ I, ∀ (k : ℕ) (d : ℝ), 0 ≤ d → d ≤ k * θ i → k * θ i ≤ π - d →
      |cos (k * θ i)| ≤ exp (-(d ^ 2) / 2) := fun i _ k d h0 h1 h2 => abs_cos_le_exp h0 h1 h2
  have p2 := pkb 2 2 (by norm_num) fun i hi => by
    have := hδ i hi 2 (2 * θ i) (by linarith [hθ0 i]) (by push_cast; linarith)
      (by push_cast; linarith [hIθle i hi, pi_pos])
    refine this.trans (le_of_eq ?_); congr 1; ring
  have p3 := pkb 3 2 (by norm_num) fun i hi => by
    have := hδ i hi 3 (3 * θ i) (by linarith [hθ0 i]) (by push_cast; linarith)
      (by push_cast; linarith [hIθle i hi, pi_pos])
    refine this.trans (exp_le_exp.2 ?_); nlinarith [sq_nonneg (θ i)]
  have p4 := pkb 4 2 (by norm_num) fun i hi => by
    have := hδ i hi 4 (2 * θ i) (by linarith [hθ0 i]) (by push_cast; linarith [hθ0 i])
      (by push_cast; linarith [hIθle i hi, pi_pos])
    refine this.trans (le_of_eq ?_); congr 1; ring
  have p5 := pkb 5 (1 / 2) (by norm_num) fun i hi => by
    have := hδ i hi 5 (θ i) (hθ0 i) (by push_cast; linarith [hθ0 i])
      (by push_cast; linarith [hIθle i hi, pi_pos])
    refine this.trans (le_of_eq ?_); congr 1; ring
  have e2 : exp (-(2 * (π ^ 2 / 9 * (5 / 2)))) ≤ 42 / 10000 :=
    (le_of_eq (by congr 1; ring)).trans H2_le
  have e5 : exp (-(1 / 2 * (π ^ 2 / 9 * (5 / 2)))) ≤ 2541 / 10000 :=
    (le_of_eq (by congr 1; ring)).trans H5_le
  have q2 := (abs_le.1 (p2.trans e2))
  have q3 := (abs_le.1 (p3.trans e2))
  have q4 := (abs_le.1 (p4.trans e2))
  have q5 := (abs_le.1 (p5.trans e5))
  have q1 := p1.trans H1_le
  simp only [c5] at hM
  norm_num at hM
  linarith [q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2]

end Hamming
