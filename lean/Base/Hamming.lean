import Base.Rademacher

/-!
# From the Fang–Huang inequality to average Hamming distance (Section 2 of the paper)

Assuming `FHIneq` (and `FHEq` for the equality case) we prove: every `F ⊆ {0,1}^n` with
`|F| = 2^(n-4)` has average distance `≥ (n-4)/2`, with equality iff `F` is a subcube of codimension 4.
-/

open Finset Real

namespace Hamming

variable {n : ℕ}

lemma sum_ite_univ {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α) (f : α → ℝ) :
    ∑ x, (if x ∈ C then f x else 0) = ∑ x ∈ C, f x := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

/-- `c_i = Σ_{x ∈ F} (±1)^{x_i}` (this is `2^n · f̂({i})` up to sign) -/
noncomputable def cco (F : Finset (Fin n → Bool)) (i : Fin n) : ℝ := ∑ x ∈ F, sgn (x i)

lemma hdist_eq (x y : Fin n → Bool) :
    (hdist x y : ℝ) = ∑ i, (1 - sgn (x i) * sgn (y i)) / 2 := by
  unfold hdist
  rw [Finset.card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp <;> norm_num

lemma sum_hdist (F : Finset (Fin n → Bool)) :
    ∑ x ∈ F, ∑ y ∈ F, (hdist x y : ℝ) = ∑ i, ((F.card : ℝ) ^ 2 - cco F i ^ 2) / 2 := by
  have key : ∀ i, ∑ x ∈ F, ∑ y ∈ F, (1 - sgn (x i) * sgn (y i)) / 2 =
      ((F.card : ℝ) ^ 2 - cco F i ^ 2) / 2 := by
    intro i
    simp only [cco, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  simp_rw [hdist_eq]
  calc _ = ∑ x ∈ F, ∑ i, ∑ y ∈ F, (1 - sgn (x i) * sgn (y i)) / 2 :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ i, ∑ x ∈ F, ∑ y ∈ F, (1 - sgn (x i) * sgn (y i)) / 2 := sum_comm
    _ = _ := sum_congr rfl fun i _ => key i

lemma avgDist_eq (F : Finset (Fin n → Bool)) (hF : F.Nonempty) :
    avgDist F = (n : ℝ) / 2 - (∑ i, cco F i ^ 2) / (2 * (F.card : ℝ) ^ 2) := by
  have hM : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold avgDist
  rw [sum_hdist, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma abs_cco_le (F : Finset (Fin n → Bool)) (i : Fin n) : |cco F i| ≤ F.card := by
  unfold cco
  calc |∑ x ∈ F, sgn (x i)| ≤ ∑ x ∈ F, |sgn (x i)| := abs_sum_le_sum_abs _ _
    _ = (F.card : ℝ) := by simp [abs_sgn]

lemma pow_n_eq (hn : 4 ≤ n) : (2 : ℝ) ^ n = 16 * 2 ^ (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp [pow_add]; ring

/-- the core of the deduction: if `Σ c_i² ≥ 4 M²` then equality holds and the associated
coefficient vector attains `E h = 1/8` -/
lemma key (FH : FHIneq) (hn : 4 ≤ n) (F : Finset (Fin n → Bool)) (hF : F.card = 2 ^ (n - 4))
    (hW : 4 * (F.card : ℝ) ^ 2 ≤ ∑ i, cco F i ^ 2) :
    ∑ i, cco F i ^ 2 = 4 * (F.card : ℝ) ^ 2 ∧
      (∀ i, |2 * cco F i / Real.sqrt (∑ j, cco F j ^ 2)| ≤ 1) ∧
      ∑ i, (2 * cco F i / Real.sqrt (∑ j, cco F j ^ 2)) ^ 2 = 4 ∧
      Esign (fun ε => hinge (rsum (fun i => 2 * cco F i / Real.sqrt (∑ j, cco F j ^ 2)) ε)) = 1 / 8 := by
  set M : ℝ := (F.card : ℝ) with hMdef
  set W := ∑ i, cco F i ^ 2 with hWdef
  have hM : (0 : ℝ) < M := by rw [hMdef, hF]; positivity
  have hW0 : 0 < W := by nlinarith
  set R := Real.sqrt W with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hW0
  have hRR : R ^ 2 = W := Real.sq_sqrt hW0.le
  have h2M : 2 * M ≤ R := by
    rw [hR]; apply Real.le_sqrt_of_sq_le; nlinarith
  set a : Fin n → ℝ := fun i => 2 * cco F i / R with ha
  have ha1 : ∀ i, |a i| ≤ 1 := by
    intro i
    simp only [ha, abs_div, abs_mul, abs_two, abs_of_pos hR0]
    rw [div_le_one hR0]
    have := abs_cco_le F i
    rw [← hMdef] at this
    linarith
  have has : ∑ i, a i ^ 2 = 4 := by
    simp only [ha, div_pow, mul_pow, ← sum_div, ← mul_sum, hRR]
    field_simp
    ring
  have hE := FH n a ha1 has
  -- E[1_F X]
  have hpow := pow_n_eq hn
  have hFM : (2 : ℝ) ^ (n - 4) = M := by rw [hMdef, hF]; push_cast; ring
  rw [hFM] at hpow
  have hfX : Esign (fun x => if x ∈ F then rsum a x else 0) = 2 * R / 2 ^ n := by
    unfold Esign
    rw [sum_ite_univ]
    simp only [rsum, sum_add_distrib]
    rw [sum_comm]
    have : ∑ i, ∑ x ∈ F, sgn (x i) * a i = ∑ i, a i * cco F i := by
      refine sum_congr rfl fun i _ => ?_
      simp only [cco, mul_sum]; exact sum_congr rfl fun x _ => mul_comm _ _
    rw [this]
    have : ∑ i, a i * cco F i = 2 * W / R := by
      simp only [ha, hWdef, sum_div, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [this, ← hRR]
    field_simp
  have hpt : ∀ x, (if x ∈ F then rsum a x else 0) ≤
      (if x ∈ F then (3 : ℝ) else 0) + max (rsum a x - 3) 0 := by
    intro x
    split_ifs
    · have := le_max_left (rsum a x - 3) 0; linarith
    · simp
  have h3 : Esign (fun x : Fin n → Bool => if x ∈ F then (3 : ℝ) else 0) = 3 * M / 2 ^ n := by
    unfold Esign
    rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hMdef]; ring
  have hchain := Esign_mono hpt
  rw [Esign_add, hfX, h3, Esign_pos_part] at hchain
  rw [hpow] at hchain
  have hR2 : R ≤ 2 * M := by
    have e1 : 3 * M / (16 * M) = 3 / 16 := by rw [div_eq_iff (by positivity)]; ring
    have : 2 * R / (16 * M) ≤ 1 / 4 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hReq : R = 2 * M := le_antisymm hR2 h2M
  refine ⟨?_, ha1, has, ?_⟩
  · rw [← hRR, hReq]; ring
  · apply le_antisymm hE
    rw [hReq] at hchain
    have : 2 * (2 * M) / (16 * M) = 1 / 4 := by rw [div_eq_iff (by positivity)]; ring
    have : 3 * M / (16 * M) = 3 / 16 := by rw [div_eq_iff (by positivity)]; ring
    linarith

theorem sum_cco_sq_le (FH : FHIneq) (hn : 4 ≤ n) (F : Finset (Fin n → Bool))
    (hF : F.card = 2 ^ (n - 4)) : ∑ i, cco F i ^ 2 ≤ 4 * (F.card : ℝ) ^ 2 := by
  by_contra h
  push_neg at h
  have := (key FH hn F hF h.le).1
  linarith

lemma card_pos_of {F : Finset (Fin n → Bool)} (hF : F.card = 2 ^ (n - 4)) : F.Nonempty := by
  rw [← Finset.card_pos, hF]; positivity

/-- **Average distance at density 1/16** (assuming the Fang–Huang inequality) -/
theorem avgDist_ge_of_FH (FH : FHIneq) (hn : 4 ≤ n) (F : Finset (Fin n → Bool))
    (hF : F.card = 2 ^ (n - 4)) : ((n : ℝ) - 4) / 2 ≤ avgDist F := by
  have hne := card_pos_of hF
  have hM : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  rw [avgDist_eq F hne]
  have := sum_cco_sq_le FH hn F hF
  have : (∑ i, cco F i ^ 2) / (2 * (F.card : ℝ) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

lemma all_true_of_sum (F : Finset (Fin n → Bool)) (i : Fin n) (h : cco F i = F.card) :
    ∀ x ∈ F, x i = true := by
  have h0 : ∑ x ∈ F, (1 - sgn (x i)) = 0 := by
    rw [sum_sub_distrib, show ∑ x ∈ F, sgn (x i) = F.card from h]; simp
  have hnn : ∀ x ∈ F, 0 ≤ 1 - sgn (x i) := fun x _ => by cases x i <;> simp
  intro x hx
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 x hx
  revert this; cases x i <;> simp

lemma all_false_of_sum (F : Finset (Fin n → Bool)) (i : Fin n) (h : cco F i = - F.card) :
    ∀ x ∈ F, x i = false := by
  have h0 : ∑ x ∈ F, (1 + sgn (x i)) = 0 := by
    rw [sum_add_distrib]
    have : ∑ x ∈ F, sgn (x i) = - F.card := h
    rw [this]; simp
  have hnn : ∀ x ∈ F, 0 ≤ 1 + sgn (x i) := fun x _ => by cases x i <;> simp
  intro x hx
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 x hx
  revert this; cases x i <;> simp

lemma subcube_eq_piFinset (S : Finset (Fin n)) (b : Fin n → Bool) :
    subcube S b = Fintype.piFinset (fun i => if i ∈ S then ({b i} : Finset Bool) else univ) := by
  ext x
  simp only [subcube, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h i; split_ifs with hi
    · simp [h i hi]
    · simp
  · intro h i hi; have := h i; simp [hi] at this; exact this

lemma card_subcube (S : Finset (Fin n)) (b : Fin n → Bool) :
    (subcube S b).card = 2 ^ (n - S.card) := by
  rw [subcube_eq_piFinset, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ S then ({b i} : Finset Bool) else univ).card = if i ∈ S then 1 else 2 := by
    intro i; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp only [prod_const_one, prod_const, one_mul]
  congr 1
  rw [Finset.filter_not, card_sdiff_of_subset (filter_subset _ _)]
  simp

/-- flip coordinate `i` -/
def flipAt (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by ext j; by_cases h : j = i <;> simp [Function.update, h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [Function.update, h]

lemma cco_subcube_out (S : Finset (Fin n)) (b : Fin n → Bool) (i : Fin n) (hi : i ∉ S) :
    cco (subcube S b) i = 0 := by
  set C := subcube S b
  have hmem : ∀ x, flipAt i x ∈ C ↔ x ∈ C := by
    intro x
    simp only [C, subcube, mem_filter, mem_univ, true_and, flipAt, Equiv.coe_fn_mk]
    constructor
    · intro h j hj
      have := h j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [Function.update, hji] using this
    · intro h j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [Function.update, hji] using h j hj
  have e1 : cco C i = ∑ x, if x ∈ C then sgn (x i) else 0 := by
    rw [cco, sum_ite_univ]
  have e2 : (∑ x, if x ∈ C then sgn (x i) else 0) =
      ∑ x, if flipAt i x ∈ C then sgn ((flipAt i x) i) else 0 :=
    (Equiv.sum_comp (flipAt i) (fun x => if x ∈ C then sgn (x i) else 0)).symm
  have e3 : ∀ x, (if flipAt i x ∈ C then sgn ((flipAt i x) i) else 0) =
      -(if x ∈ C then sgn (x i) else 0) := by
    intro x
    have := hmem x
    by_cases hx : x ∈ C
    · have hx' : flipAt i x ∈ C := this.2 hx
      rw [if_pos hx', if_pos hx]; simp [flipAt, sgn_not]
    · have hx' : flipAt i x ∉ C := fun h => hx (this.1 h)
      simp [hx, hx']
  rw [e2] at e1
  simp only [e3, sum_neg_distrib] at e1
  have : ∑ x, (if x ∈ C then sgn (x i) else 0) = cco C i := by
    rw [cco, sum_ite_univ]
  linarith

lemma cco_subcube_in (S : Finset (Fin n)) (b : Fin n → Bool) (i : Fin n) (hi : i ∈ S) :
    cco (subcube S b) i ^ 2 = ((subcube S b).card : ℝ) ^ 2 := by
  have : cco (subcube S b) i = sgn (b i) * (subcube S b).card := by
    rw [cco, Finset.card_eq_sum_ones, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [subcube, mem_filter, mem_univ, true_and] at hx
    rw [hx i hi]; simp
  rw [this, mul_pow, sgn_sq, one_mul]

/-- **Equality case** (assuming the Fang–Huang inequality and its equality characterisation) -/
theorem avgDist_eq_iff_of_FH (FH : FHIneq) (FHe : FHEq) (hn : 4 ≤ n)
    (F : Finset (Fin n → Bool)) (hF : F.card = 2 ^ (n - 4)) :
    avgDist F = ((n : ℝ) - 4) / 2 ↔ ∃ S : Finset (Fin n), ∃ b : Fin n → Bool,
      S.card = 4 ∧ F = subcube S b := by
  have hne := card_pos_of hF
  have hM : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  rw [avgDist_eq F hne]
  constructor
  · intro h
    have hW : ∑ i, cco F i ^ 2 = 4 * (F.card : ℝ) ^ 2 := by
      field_simp at h; linarith
    obtain ⟨-, ha1, has, hE⟩ := key FH hn F hF hW.ge
    obtain ⟨S, hS, hS1, -⟩ := (FHe n _ ha1 has).1 hE
    have hR : Real.sqrt (∑ j, cco F j ^ 2) = 2 * F.card := by
      rw [hW, show 4 * (F.card : ℝ) ^ 2 = (2 * F.card) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    refine ⟨S, fun i => decide (0 < cco F i), hS, ?_⟩
    have hsub : F ⊆ subcube S (fun i => decide (0 < cco F i)) := by
      intro x hx
      simp only [subcube, mem_filter, mem_univ, true_and]
      intro i hi
      have h1 := hS1 i hi
      rw [hR, abs_div, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < 2 * F.card),
        div_eq_one_iff_eq (by positivity)] at h1
      rcases abs_cases (cco F i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hc : cco F i = F.card := by linarith
        rw [all_true_of_sum F i hc x hx]; simp [hc, hM]
      · have hc : cco F i = - F.card := by linarith
        rw [all_false_of_sum F i hc x hx]; simp [hc]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_subcube, hS, hF]
  · rintro ⟨S, b, hS, rfl⟩
    have hW : ∑ i, cco (subcube S b) i ^ 2 = 4 * ((subcube S b).card : ℝ) ^ 2 := by
      rw [← Finset.sum_add_sum_compl S]
      have h1 : ∑ i ∈ S, cco (subcube S b) i ^ 2 = ∑ i ∈ S, ((subcube S b).card : ℝ) ^ 2 :=
        sum_congr rfl fun i hi => cco_subcube_in S b i hi
      have h2 : ∑ i ∈ Sᶜ, cco (subcube S b) i ^ 2 = 0 :=
        sum_eq_zero fun i hi => by rw [cco_subcube_out S b i (Finset.mem_compl.1 hi)]; ring
      rw [h1, h2, sum_const, hS]; simp
    rw [hW]; field_simp

end Hamming
