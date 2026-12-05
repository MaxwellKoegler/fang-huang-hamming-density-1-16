import Base.Cert.Cells

/-!
# Soundness of the pool bounds `poolUB`, `poolLB`

The pool consists of coordinates with `|a_i| ≤ 3/8`.
-/

open Real Set Finset

namespace HCert

/-- `|cos y| ≤ exp(-z²/2)` when `0 ≤ z ≤ y` and `y + z ≤ π` -/
lemma abs_cos_le_exp_of (y z : ℝ) (hz0 : 0 ≤ z) (hzy : z ≤ y) (hyz : y + z ≤ π) :
    |cos y| ≤ exp (-z ^ 2 / 2) := by
  have hp := pi_pos
  rcases le_or_gt y (π / 2) with h | h
  · have hc : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    rw [abs_of_nonneg hc]
    refine (Hamming.cos_le_exp_neg_sq (by linarith) h).trans (exp_le_exp.2 ?_)
    nlinarith
  · have hc : cos y ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith)
    rw [abs_of_nonpos hc, ← cos_pi_sub]
    refine (Hamming.cos_le_exp_neg_sq (by linarith) (by linarith)).trans (exp_le_exp.2 ?_)
    nlinarith

lemma mu_cast (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) :
    ((mu k : ℚ) : ℝ) = if k = 5 then 1 / 2 else if k = 6 then 2 / 9 else (k : ℝ) * k / 18 := by
  interval_cases k <;> simp [mu] <;> norm_num

lemma mu_nonneg (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) : (0 : ℚ) ≤ mu k := by
  interval_cases k <;> simp [mu] <;> norm_num

/-- pointwise pool bound -/
lemma pool_pt (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 3 / 8) :
    |cos ((k : ℝ) * (π / 3) * x)| ≤ exp (-(((mu k : ℚ) : ℝ) * π ^ 2 * x ^ 2)) := by
  have hp := pi_pos
  rw [mu_cast k hk1 hk2]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rcases (show k ≤ 4 ∨ k = 5 ∨ k = 6 by omega) with h | rfl | rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast h
    have hkx : (k : ℝ) * x ≤ 3 / 2 := by nlinarith
    have := abs_cos_le_exp_of ((k : ℝ) * (π / 3) * x) ((k : ℝ) * (π / 3) * x) (by positivity) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_left hkx hp.le])
    exact this.trans (le_of_eq (congrArg exp (by ring)))
  · rw [if_pos rfl]
    have := abs_cos_le_exp_of (((5 : ℕ) : ℝ) * (π / 3) * x) (π * x) (by positivity)
      (by push_cast; nlinarith) (by push_cast; nlinarith)
    exact this.trans (le_of_eq (congrArg exp (by ring)))
  · rw [if_neg (by omega), if_pos rfl]
    have := abs_cos_le_exp_of (((6 : ℕ) : ℝ) * (π / 3) * x) ((2 * π / 3) * x) (by positivity)
      (by push_cast; nlinarith) (by push_cast; nlinarith)
    exact this.trans (le_of_eq (congrArg exp (by ring)))

theorem poolUB_sound (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 3 / 8) (slo : ℚ) (hs : (slo : ℝ) ≤ ∑ i ∈ S, x i ^ 2) :
    |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| ≤ ((poolUB k slo : ℚ) : ℝ) := by
  rw [Finset.abs_prod]
  unfold poolUB
  split_ifs with h
  · simp only [Rat.cast_one]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_cos_le_one _)
  · have hb : ∏ i ∈ S, |cos ((k : ℝ) * (π / 3) * x i)| ≤
        exp (-(((mu k : ℚ) : ℝ) * π ^ 2 * ∑ i ∈ S, x i ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        (fun i hi => pool_pt k hk1 hk2 _ (hx i hi).1 (hx i hi).2)
    refine hb.trans (exp_neg_le_expNegUp _ _ ?_ ?_)
    · have := mu_nonneg k hk1 hk2
      have : (0 : ℝ) ≤ ((mu k : ℚ) : ℝ) := by exact_mod_cast this
      positivity
    · push_cast
      have hm : (0 : ℝ) ≤ ((mu k : ℚ) : ℝ) := by exact_mod_cast mu_nonneg k hk1 hk2
      have hp0 : (0 : ℝ) ≤ ((PLO : ℚ) : ℝ) := by exact_mod_cast PLO_pos.le
      have hp := PLO_lt
      have hsl : (0 : ℝ) ≤ slo := by
        have : (0 : ℚ) ≤ slo := by push Not at h; exact h.le
        exact_mod_cast this
      have h1 : ((PLO : ℚ) : ℝ) * PLO ≤ π ^ 2 := by nlinarith
      have h2 : ((mu k : ℚ) : ℝ) * (PLO * PLO) ≤ ((mu k : ℚ) : ℝ) * π ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hm
      calc ((mu k : ℚ) : ℝ) * PLO * PLO * slo = ((mu k : ℚ) : ℝ) * (PLO * PLO) * slo := by ring
        _ ≤ ((mu k : ℚ) : ℝ) * π ^ 2 * slo := mul_le_mul_of_nonneg_right h2 hsl
        _ ≤ ((mu k : ℚ) : ℝ) * π ^ 2 * ∑ i ∈ S, x i ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity)

/-! ### pool lower bound (k ≤ 4) -/

lemma poolLBAux_le_acc (k : ℕ) (cr slo shi : ℚ) : ∀ Q acc, poolLBAux k cr slo shi Q acc ≤ acc := by
  intro Q
  induction Q with
  | zero => intro acc; simp [poolLBAux]
  | succ Q ih =>
    intro acc
    simp only [poolLBAux]
    split_ifs
    · exact (ih _).trans (min_le_left _ _)
    · exact ih _

lemma poolLBAux_nonneg (k : ℕ) (cr slo shi : ℚ) (hcr : 0 ≤ cr) :
    ∀ Q acc, 0 ≤ acc → 0 ≤ poolLBAux k cr slo shi Q acc := by
  intro Q
  induction Q with
  | zero => intro acc h; simpa [poolLBAux] using h
  | succ Q ih =>
    intro acc h
    simp only [poolLBAux]
    split_ifs
    · exact ih _ (le_min h (rdn_nonneg (mul_nonneg (powDn_nonneg hcr _) (infAbs_nonneg _))))
    · exact ih _ h

lemma poolLBAux_le (k : ℕ) (cr slo shi : ℚ) (q : ℕ)
    (hc : max 0 (slo - (q : ℚ) * 9 / 64) ≤ min (9 / 64) (shi - (q : ℚ) * 9 / 64)) :
    ∀ Q acc, q < Q → poolLBAux k cr slo shi Q acc ≤
      rdn (powDn cr q * infAbs (cosRange (xlo k (sqrtLo (max 0 (slo - (q : ℚ) * 9 / 64))))
        (xhi k (sqrtHi (min (9 / 64) (shi - (q : ℚ) * 9 / 64)))))) := by
  intro Q
  induction Q with
  | zero => intro acc h; omega
  | succ Q ih =>
    intro acc h
    simp only [poolLBAux]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · split_ifs
      · exact ih _ h
      · exact ih _ h
    · rw [if_pos hc]
      exact (poolLBAux_le_acc _ _ _ _ _ _).trans (min_le_right _ _)

lemma poolLB_nonneg (k : ℕ) (slo shi : ℚ) : 0 ≤ poolLB k slo shi :=
  poolLBAux_nonneg _ _ _ _ (ptLo_nonneg _ _) _ _ zero_le_one

lemma pool_hint (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4) :
    ∀ b ∈ Ioo ((0 : ℝ) ^ 2) ((((3 / 8 : ℚ)) : ℝ) ^ 2), cos ((k : ℝ) * (π / 3) * √b) ≠ 0 := by
  intro b hb
  have hp := pi_pos
  push_cast at hb
  have hb0 : 0 < b := by simpa using hb.1
  have hs0 : 0 ≤ √b := Real.sqrt_nonneg b
  have hs1 : √b < 3 / 8 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [hb.2]
  have hk : (k : ℝ) ≤ 4 := by exact_mod_cast hk2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  apply ne_of_gt
  apply cos_pos_of_mem_Ioo
  constructor
  · have : 0 ≤ (k : ℝ) * (π / 3) * √b := by positivity
    linarith
  · have : (k : ℝ) * √b < 3 / 2 := by nlinarith
    nlinarith

theorem poolLB_sound (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4) {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 3 / 8) (slo shi : ℚ) (hlo : (slo : ℝ) ≤ ∑ i ∈ S, x i ^ 2)
    (hhi : ∑ i ∈ S, x i ^ 2 ≤ (shi : ℝ)) :
    ((poolLB k slo shi : ℚ) : ℝ) ≤ |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| := by
  by_cases hN : S.card = 0
  · rw [Finset.card_eq_zero.1 hN, Finset.prod_empty, abs_one]
    unfold poolLB; exact_mod_cast poolLBAux_le_acc _ _ _ _ _ (1 : ℚ)
  set N := S.card
  obtain ⟨g, hg, hprod, hsum⟩ := finset_to_fin S
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  have hγ := gamma_pos hk1
  set r : ℝ := ((3 / 8 : ℚ) : ℝ)
  have hr0 : 0 ≤ r := by norm_num [r]
  set a : Fin N → ℝ := fun t => x (g t)
  have ha0 : ∀ t, 0 ≤ a t := fun t => (hx _ (hg t)).1
  have ha : ∀ t, a t ^ 2 ∈ Icc ((0 : ℝ) ^ 2) (r ^ 2) := fun t =>
    ⟨by rw [zero_pow two_ne_zero]; exact sq_nonneg _, pow_le_pow_left₀ (ha0 t) (by norm_num [r]; exact (hx _ (hg t)).2) 2⟩
  obtain ⟨p, q, hpq, f, hf, hfs, hval⟩ :=
    cell_lower' hγ le_rfl hr0 (pool_hint k hk1 hk2) N hNp a ha0 ha
  rw [hprod, Finset.abs_prod]
  refine le_trans ?_ hval
  have e1 : |cos ((k : ℝ) * (π / 3) * 0)| ^ p = 1 := by simp
  have e2 : (p : ℝ) * 0 ^ 2 = 0 := by simp
  rw [e1, one_mul]; rw [e2, zero_add] at hfs
  have hm : ∑ t, a t ^ 2 = ∑ i ∈ S, x i ^ 2 := (hsum (fun i => x i ^ 2)).symm
  have hf0 : 0 ≤ f := by simpa using hf.1
  have hr2 : r ^ 2 = 9 / 64 := by norm_num [r]
  have hf1 : ((max 0 (slo - (q : ℚ) * 9 / 64) : ℚ) : ℝ) ≤ f := by
    push_cast; refine max_le hf0 ?_
    rw [hr2] at hfs; linarith
  have hf2 : f ≤ ((min (9 / 64) (shi - (q : ℚ) * 9 / 64) : ℚ) : ℝ) := by
    push_cast; refine le_min (by rw [← hr2]; exact hf.2) ?_
    rw [hr2] at hfs; linarith
  have hc : max 0 (slo - (q : ℚ) * 9 / 64) ≤ min (9 / 64) (shi - (q : ℚ) * 9 / 64) := by
    exact_mod_cast hf1.trans hf2
  have hqQ : q < (shi * 64 / 9).floor.toNat + 1 := by
    have h1 : (q : ℝ) * 9 / 64 ≤ shi := by rw [hr2] at hfs; linarith
    have h2 : (q : ℚ) ≤ shi * 64 / 9 := by
      have : (q : ℝ) ≤ (shi : ℝ) * 64 / 9 := by linarith
      exact_mod_cast this
    have h3 : (q : ℤ) ≤ (shi * 64 / 9).floor := Int.le_floor.2 (by exact_mod_cast h2)
    omega
  have hloop := poolLBAux_le k (ptLo k (3 / 8)) slo shi q hc _ 1 hqQ
  unfold poolLB
  refine le_trans (Rat.cast_le.2 hloop) ?_
  have hsq1 := sqrtLo_le _ _ hf1
  have hsq2 := le_sqrtHi _ _ hf0 hf2
  have hrange := arg_range k _ _ (√f) (sqrtLo_nonneg _) hsq1 hsq2
  have hC := infAbs_ok (cosRange_sound _ _ _ hrange.1 hrange.2)
  have hC0 := infAbs_nonneg (cosRange (xlo k (sqrtLo (max 0 (slo - (q : ℚ) * 9 / 64))))
    (xhi k (sqrtHi (min (9 / 64) (shi - (q : ℚ) * 9 / 64)))))
  have hB := powDn_le (ptLo_nonneg k (3 / 8)) (ptLo_ok k (3 / 8) (by norm_num)) q
  have hB0 := powDn_nonneg (ptLo_nonneg k (3 / 8)) q
  apply rdn_le'
  rw [Rat.cast_mul]
  exact mul_le_mul hB hC (Rat.cast_nonneg.2 hC0) (pow_nonneg (abs_nonneg _) _)

end HCert
