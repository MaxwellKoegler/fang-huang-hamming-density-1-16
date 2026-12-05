import Base.Cert.Prim
import Base.Concave
import Base.CosExp

/-!
# Soundness of the cell and pool bounds of the checker

Signs of `cos(kπa/3)` on the cells (Table 1), and the rational bounds `cellUBo`, `cellLBo`,
`poolUB`, `poolLB` for products over a finite set of coordinates.
-/

open Real Set Finset

namespace HCert

/-! ### signs -/

lemma cos_pos_aux (k a : ℝ) (t : ℤ) (h1 : 2 * t - 1 / 2 < k * a / 3) (h2 : k * a / 3 < 2 * t + 1 / 2) :
    0 < cos (k * (π / 3) * a) := by
  rw [← cos_sub_int_mul_two_pi _ t]
  apply cos_pos_of_mem_Ioo
  have hp := pi_pos
  constructor <;> nlinarith

lemma cos_neg_aux (k a : ℝ) (t : ℤ) (h1 : 2 * t + 1 / 2 < k * a / 3) (h2 : k * a / 3 < 2 * t + 3 / 2) :
    0 < -cos (k * (π / 3) * a) := by
  rw [← cos_sub_int_mul_two_pi _ t]
  have hp := pi_pos
  have := cos_neg_of_pi_div_two_lt_of_lt (x := k * (π / 3) * a - t * (2 * π)) (by nlinarith) (by nlinarith)
  linarith

lemma cos_nonneg_aux (k a : ℝ) (t : ℤ) (h1 : 2 * t - 1 / 2 ≤ k * a / 3) (h2 : k * a / 3 ≤ 2 * t + 1 / 2) :
    0 ≤ cos (k * (π / 3) * a) := by
  rw [← cos_sub_int_mul_two_pi _ t]
  apply cos_nonneg_of_mem_Icc
  have hp := pi_pos
  constructor <;> nlinarith

lemma cos_nonpos_aux (k a : ℝ) (t : ℤ) (h1 : 2 * t + 1 / 2 ≤ k * a / 3) (h2 : k * a / 3 ≤ 2 * t + 3 / 2) :
    0 ≤ -cos (k * (π / 3) * a) := by
  rw [← cos_sub_int_mul_two_pi _ t]
  have hp := pi_pos
  have := cos_nonpos_of_pi_div_two_le_of_le (x := k * (π / 3) * a - t * (2 * π)) (by nlinarith) (by nlinarith)
  linarith

lemma ee_cast (j : ℕ) : ((ee j : ℚ) : ℝ) = if j = 0 then 3 / 8 else if j = 1 then 1 / 2 else
    if j = 2 then 3 / 4 else if j = 3 then 9 / 10 else 1 := by
  match j with
  | 0 => simp [ee]
  | 1 => simp [ee]
  | 2 => simp [ee]
  | 3 => simp [ee]
  | n + 4 => simp [ee]

lemma ee_nonneg_q (j : ℕ) : (0 : ℚ) ≤ ee j := by
  unfold ee; split <;> norm_num

lemma ee_nonneg (j : ℕ) : (0 : ℝ) ≤ ((ee j : ℚ) : ℝ) := by
  rw [ee_cast]; split_ifs <;> norm_num

/-- strict sign on the open cell -/
lemma cell_sign_open (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4) (a : ℝ)
    (h1 : ((ee (j - 1) : ℚ) : ℝ) < a) (h2 : a < ((ee j : ℚ) : ℝ)) :
    0 < ((sg k j : ℤ) : ℝ) * cos ((k : ℝ) * (π / 3) * a) := by
  interval_cases k <;> interval_cases j
  · rw [show sg 1 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 2 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 3 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 2 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 5 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 6 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_neg_aux 6 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 3 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 6 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_pos_aux 6 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith

/-- weak sign on the closed cell -/
lemma cell_sign_closed (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4) (a : ℝ)
    (h1 : ((ee (j - 1) : ℚ) : ℝ) ≤ a) (h2 : a ≤ ((ee j : ℚ) : ℝ)) :
    0 ≤ ((sg k j : ℤ) : ℝ) * cos ((k : ℝ) * (π / 3) * a) := by
  interval_cases k <;> interval_cases j
  · rw [show sg 1 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 2 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 3 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 1 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 1 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 2 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 2 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 2 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 1 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 3 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 3 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 4 4 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 4 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 3 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 5 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 5 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 5 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 1 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 6 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 2 = -1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonpos_aux 6 a 0 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 3 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 6 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  · rw [show sg 6 4 = 1 from rfl]; norm_num [ee] at h1 h2 ⊢
    have := cos_nonneg_aux 6 a 1 (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith

lemma sg_sq (k j : ℕ) : (sg k j) ^ 2 = 1 := by
  unfold sg; split <;> (try split_ifs) <;> norm_num


/-! ### finsets to `Fin N` -/

lemma finset_to_fin {ι : Type*} (S : Finset ι) :
    ∃ g : Fin S.card → ι, (∀ t, g t ∈ S) ∧ (∀ f : ι → ℝ, ∏ i ∈ S, f i = ∏ t, f (g t)) ∧
      (∀ f : ι → ℝ, ∑ i ∈ S, f i = ∑ t, f (g t)) := by
  refine ⟨fun t => (S.equivFin.symm t).1, fun t => (S.equivFin.symm t).2, ?_, ?_⟩
  · intro f
    rw [← Finset.prod_coe_sort S f]
    exact (Equiv.prod_comp S.equivFin.symm (fun x => f x.1)).symm
  · intro f
    rw [← Finset.sum_coe_sort S f]
    exact (Equiv.sum_comp S.equivFin.symm (fun x => f x.1)).symm

lemma cell_lower' {γ l r : ℝ} (hγ : 0 < γ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hint : ∀ b ∈ Ioo (l ^ 2) (r ^ 2), cos (γ * √b) ≠ 0) (N : ℕ) (hN : 0 < N) (a : Fin N → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ^ 2 ∈ Icc (l ^ 2) (r ^ 2)) :
    ∃ p q : ℕ, p + q = N - 1 ∧ ∃ f ∈ Icc (l ^ 2) (r ^ 2), p * l ^ 2 + q * r ^ 2 + f = ∑ i, a i ^ 2 ∧
      |cos (γ * l)| ^ p * |cos (γ * r)| ^ q * |cos (γ * √f)| ≤ ∏ i, |cos (γ * a i)| := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simpa using Hamming.cell_lower hγ hl hint M a ha0 ha hr

lemma gamma_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (k : ℝ) * (π / 3) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := pi_pos; positivity

/-- no zero of `cos(γ√b)` inside a cell -/
lemma cell_hint (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4) :
    ∀ b ∈ Ioo (((ee (j - 1) : ℚ) : ℝ) ^ 2) (((ee j : ℚ) : ℝ) ^ 2),
      cos ((k : ℝ) * (π / 3) * √b) ≠ 0 := by
  intro b hb
  have h0 := ee_nonneg (j - 1)
  have h1 := ee_nonneg j
  have hb0 : 0 ≤ b := le_trans (sq_nonneg _) hb.1.le
  have l1 : ((ee (j - 1) : ℚ) : ℝ) < √b := by
    rw [Real.lt_sqrt h0]; exact hb.1
  have hr : (0 : ℝ) < ((ee j : ℚ) : ℝ) := by rw [ee_cast]; split_ifs <;> norm_num
  have l2 : √b < ((ee j : ℚ) : ℝ) := by
    rw [Real.sqrt_lt' hr]; exact hb.2
  have := cell_sign_open k j hk1 hk2 hj1 hj2 _ l1 l2
  intro hc; rw [hc, mul_zero] at this; exact lt_irrefl _ this

/-- the point lower bound `ptLo` -/
lemma ptLo_ok (k : ℕ) (l : ℚ) (hl : 0 ≤ l) :
    ((ptLo k l : ℚ) : ℝ) ≤ |cos ((k : ℝ) * (π / 3) * l)| := by
  unfold ptLo
  have h := arg_range k l l (l : ℝ) hl le_rfl le_rfl
  exact infAbs_ok (cosRange_sound _ _ _ h.1 h.2)

lemma ptLo_nonneg (k : ℕ) (l : ℚ) : 0 ≤ ptLo k l := infAbs_nonneg _

/-! ### cell upper bound -/

theorem cellUBo_sound (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4)
    {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, ((ee (j - 1) : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((ee j : ℚ) : ℝ))
    (mlo mhi : ℚ) (hlo : (mlo : ℝ) ≤ ∑ i ∈ S, x i ^ 2) (hhi : ∑ i ∈ S, x i ^ 2 ≤ (mhi : ℝ)) :
    |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| ≤ ((cellUBo k j S.card mlo mhi : ℚ) : ℝ) := by
  unfold cellUBo
  split_ifs with hN
  · rw [Finset.card_eq_zero.1 hN]; simp
  set N := S.card
  obtain ⟨g, hg, hprod, hsum⟩ := finset_to_fin S
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
  set γ := (k : ℝ) * (π / 3)
  have hγ := gamma_pos hk1
  set l : ℝ := ((ee (j - 1) : ℚ) : ℝ)
  set r : ℝ := ((ee j : ℚ) : ℝ)
  have hl0 : 0 ≤ l := ee_nonneg _
  have hr0 : 0 ≤ r := ee_nonneg _
  set a : Fin N → ℝ := fun t => x (g t)
  have ha0 : ∀ t, 0 ≤ a t := fun t => hl0.trans (hx _ (hg t)).1
  have ha : ∀ t, a t ^ 2 ∈ Icc (l ^ 2) (r ^ 2) := fun t =>
    ⟨pow_le_pow_left₀ hl0 (hx _ (hg t)).1 2, pow_le_pow_left₀ (ha0 t) (hx _ (hg t)).2 2⟩
  have hU := Hamming.cell_upper hγ (sq_nonneg l) (cell_hint k j hk1 hk2 hj1 hj2) hNp a ha0 ha
  rw [hprod, Finset.abs_prod]
  refine hU.trans ?_
  set m := ∑ t, a t ^ 2
  have hm : m = ∑ i ∈ S, x i ^ 2 := (hsum (fun i => x i ^ 2)).symm
  set α := √(m / N)
  have hmN1 : l ^ 2 ≤ m / N := by
    rw [le_div_iff₀ hNr]
    have := Finset.sum_le_sum (s := Finset.univ) fun t (_ : t ∈ Finset.univ) => (ha t).1
    simp at this; linarith
  have hmN2 : m / N ≤ r ^ 2 := by
    rw [div_le_iff₀ hNr]
    have := Finset.sum_le_sum (s := Finset.univ) fun t (_ : t ∈ Finset.univ) => (ha t).2
    simp at this; linarith
  have hα1 : l ≤ α := Real.le_sqrt_of_sq_le hmN1
  have hα2 : α ≤ r := by rw [Real.sqrt_le_left hr0]; exact hmN2
  have hα3 : ((sqrtLo (mlo / N) : ℚ) : ℝ) ≤ α := by
    apply sqrtLo_le; push_cast; rw [hm]; exact div_le_div_of_nonneg_right hlo hNr.le
  have hα4 : α ≤ ((sqrtHi (mhi / N) : ℚ) : ℝ) := by
    apply le_sqrtHi _ _ (div_nonneg (by rw [hm]; positivity) hNr.le)
    push_cast; rw [hm]; exact div_le_div_of_nonneg_right hhi hNr.le
  have h0 : (0 : ℚ) ≤ max (ee (j - 1)) (sqrtLo (mlo / N)) :=
    le_max_of_le_left (ee_nonneg_q _)
  have hrange := arg_range k (max (ee (j - 1)) (sqrtLo (mlo / N))) (min (ee j) (sqrtHi (mhi / N)))
    α h0 (by push_cast; exact max_le hα1 hα3) (by push_cast; exact le_min hα2 hα4)
  have hmem := cosRange_sound _ _ _ hrange.1 hrange.2
  have hsup := supAbs_ok hmem (abs_cos_le_one _)
  unfold cellUB
  exact pow_le_powUp (abs_nonneg _) hsup N

/-! ### cell lower bound -/

lemma cellLBAux_le_acc (k N : ℕ) (l r cl cr mlo mhi : ℚ) :
    ∀ P acc, cellLBAux k N l r cl cr mlo mhi P acc ≤ acc := by
  intro P
  induction P with
  | zero => intro acc; simp [cellLBAux]
  | succ P ih =>
    intro acc
    simp only [cellLBAux]
    split_ifs
    · exact (ih _).trans (min_le_left _ _)
    · exact ih _

lemma cellLBAux_le (k N : ℕ) (l r cl cr mlo mhi : ℚ) (p : ℕ)
    (hc : max (l * l) (mlo - ((p : ℚ) * l * l + ((N - 1 - p : ℕ) : ℚ) * r * r)) ≤
      min (r * r) (mhi - ((p : ℚ) * l * l + ((N - 1 - p : ℕ) : ℚ) * r * r))) :
    ∀ P acc, p < P → cellLBAux k N l r cl cr mlo mhi P acc ≤
      rdn (rdn (powDn cl p * powDn cr (N - 1 - p)) *
        infAbs (cosRange (xlo k (sqrtLo (max (l * l) (mlo - ((p : ℚ) * l * l + ((N - 1 - p : ℕ) : ℚ) * r * r)))))
          (xhi k (sqrtHi (min (r * r) (mhi - ((p : ℚ) * l * l + ((N - 1 - p : ℕ) : ℚ) * r * r))))))) := by
  intro P
  induction P with
  | zero => intro acc h; omega
  | succ P ih =>
    intro acc h
    simp only [cellLBAux]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · split_ifs
      · exact ih _ h
      · exact ih _ h
    · rw [if_pos hc]
      exact (cellLBAux_le_acc _ _ _ _ _ _ _ _ _ _).trans (min_le_right _ _)

theorem cellLBo_sound (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4)
    {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, ((ee (j - 1) : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((ee j : ℚ) : ℝ))
    (mlo mhi : ℚ) (hlo : (mlo : ℝ) ≤ ∑ i ∈ S, x i ^ 2) (hhi : ∑ i ∈ S, x i ^ 2 ≤ (mhi : ℝ)) :
    ((cellLBo k j S.card mlo mhi : ℚ) : ℝ) ≤ |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| := by
  unfold cellLBo
  split_ifs with hN
  · rw [Finset.card_eq_zero.1 hN]; simp
  set N := S.card
  obtain ⟨g, hg, hprod, hsum⟩ := finset_to_fin S
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  set γ := (k : ℝ) * (π / 3)
  have hγ := gamma_pos hk1
  set lq := ee (j - 1)
  set rq := ee j
  have hlq : (0 : ℚ) ≤ lq := ee_nonneg_q _
  have hrq : (0 : ℚ) ≤ rq := ee_nonneg_q _
  set l : ℝ := (lq : ℝ)
  set r : ℝ := (rq : ℝ)
  have hl0 : 0 ≤ l := ee_nonneg _
  have hr0 : 0 ≤ r := ee_nonneg _
  set a : Fin N → ℝ := fun t => x (g t)
  have ha0 : ∀ t, 0 ≤ a t := fun t => hl0.trans (hx _ (hg t)).1
  have ha : ∀ t, a t ^ 2 ∈ Icc (l ^ 2) (r ^ 2) := fun t =>
    ⟨pow_le_pow_left₀ hl0 (hx _ (hg t)).1 2, pow_le_pow_left₀ (ha0 t) (hx _ (hg t)).2 2⟩
  obtain ⟨p, q, hpq, f, hf, hfs, hval⟩ :=
    cell_lower' hγ hl0 hr0 (cell_hint k j hk1 hk2 hj1 hj2) N hNp a ha0 ha
  have hq : N - 1 - p = q := by omega
  rw [← hq] at hval
  rw [hprod, Finset.abs_prod]
  refine le_trans ?_ hval
  have hm : ∑ t, a t ^ 2 = ∑ i ∈ S, x i ^ 2 := (hsum (fun i => x i ^ 2)).symm
  set off : ℚ := (p : ℚ) * lq * lq + ((N - 1 - p : ℕ) : ℚ) * rq * rq
  have hoff : (off : ℝ) = p * l ^ 2 + q * r ^ 2 := by
    simp only [off]; rw [hq]; push_cast; ring
  have hf1 : ((max (lq * lq) (mlo - off) : ℚ) : ℝ) ≤ f := by
    push_cast; refine max_le (by nlinarith [hf.1]) ?_
    rw [hoff]; linarith
  have hf2 : f ≤ ((min (rq * rq) (mhi - off) : ℚ) : ℝ) := by
    push_cast; refine le_min (by nlinarith [hf.2]) ?_
    rw [hoff]; linarith
  have hc : max (lq * lq) (mlo - off) ≤ min (rq * rq) (mhi - off) := by
    exact_mod_cast hf1.trans hf2
  have hloop := cellLBAux_le k N lq rq (ptLo k lq) (ptLo k rq) mlo mhi p hc N 1 (by omega)
  show ((cellLBAux k N lq rq (ptLo k lq) (ptLo k rq) mlo mhi N 1 : ℚ) : ℝ) ≤ _
  refine le_trans (Rat.cast_le.2 hloop) ?_
  -- bound the candidate value
  have hf0 : 0 ≤ f := le_trans (sq_nonneg _) hf.1
  have hsq1 : ((sqrtLo (max (lq * lq) (mlo - off)) : ℚ) : ℝ) ≤ √f := sqrtLo_le _ _ hf1
  have hsq2 : √f ≤ ((sqrtHi (min (rq * rq) (mhi - off)) : ℚ) : ℝ) := le_sqrtHi _ _ hf0 hf2
  have hrange := arg_range k _ _ (√f) (sqrtLo_nonneg _) hsq1 hsq2
  have hC := infAbs_ok (cosRange_sound _ _ _ hrange.1 hrange.2)
  have hC0 := infAbs_nonneg (cosRange (xlo k (sqrtLo (max (lq * lq) (mlo - off))))
    (xhi k (sqrtHi (min (rq * rq) (mhi - off)))))
  have hA := powDn_le (ptLo_nonneg k lq) (ptLo_ok k lq hlq) p
  have hB := powDn_le (ptLo_nonneg k rq) (ptLo_ok k rq hrq) (N - 1 - p)
  have hA0 := powDn_nonneg (ptLo_nonneg k lq) p
  have hB0 := powDn_nonneg (ptLo_nonneg k rq) (N - 1 - p)
  apply rdn_le'
  rw [Rat.cast_mul]
  have h1 : ((rdn (powDn (ptLo k lq) p * powDn (ptLo k rq) (N - 1 - p)) : ℚ) : ℝ) ≤
      |cos (γ * l)| ^ p * |cos (γ * r)| ^ (N - 1 - p) := by
    apply rdn_le'; rw [Rat.cast_mul]
    exact mul_le_mul hA hB (Rat.cast_nonneg.2 hB0) (pow_nonneg (abs_nonneg _) _)
  exact mul_le_mul h1 hC (Rat.cast_nonneg.2 hC0)
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))

end HCert
