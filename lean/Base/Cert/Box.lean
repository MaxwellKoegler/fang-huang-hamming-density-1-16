import Base.Cert.Pool

/-!
# Soundness of `termK`, `boxBound` and the branch and bound `bb`

A vector `x` (absolute values of `a`) *fits* a box when its class counts and class masses lie
in the box.  Then `F(x) ≤ boxBound b`, and `bb` returning `true` certifies `F(x) < thr`.
-/

open Real Set Finset

namespace HCert

/-- class of a coordinate: `0` pool `[0,3/8]`, then cells `(3/8,1/2]`, `(1/2,3/4]`, `(3/4,9/10]`,
`(9/10,1]` -/
noncomputable def cls (t : ℝ) : ℕ :=
  if t ≤ 3 / 8 then 0 else if t ≤ 1 / 2 then 1 else if t ≤ 3 / 4 then 2 else if t ≤ 9 / 10 then 3
  else 4

lemma cls_lt (t : ℝ) : cls t < 5 := by unfold cls; split_ifs <;> norm_num

variable {n : ℕ}

/-- the coordinates of class `j` -/
noncomputable def C (x : Fin n → ℝ) (j : ℕ) : Finset (Fin n) := univ.filter fun i => cls (x i) = j

noncomputable def mass (x : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i ∈ C x j, x i ^ 2

def bn (b : Box) : ℕ → ℕ
  | 1 => b.n1 | 2 => b.n2 | 3 => b.n3 | _ => b.n4
def bl (b : Box) : ℕ → ℚ
  | 1 => b.l1 | 2 => b.l2 | 3 => b.l3 | _ => b.l4
def bh (b : Box) : ℕ → ℚ
  | 1 => b.h1 | 2 => b.h2 | 3 => b.h3 | _ => b.h4

structure Fits (b : Box) (x : Fin n → ℝ) : Prop where
  bnd : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  tot : ∑ i, x i ^ 2 = 4
  cnt : ∀ j, 1 ≤ j → j ≤ 4 → (C x j).card = bn b j
  lo : ∀ j, 1 ≤ j → j ≤ 4 → ((bl b j : ℚ) : ℝ) ≤ mass x j
  hi : ∀ j, 1 ≤ j → j ≤ 4 → mass x j ≤ ((bh b j : ℚ) : ℝ)

lemma mem_C {x : Fin n → ℝ} {i : Fin n} {j : ℕ} : i ∈ C x j ↔ cls (x i) = j := by simp [C]

lemma cell_bounds {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 4) :
    ∀ i ∈ C x j, ((ee (j - 1) : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((ee j : ℚ) : ℝ) := by
  intro i hi
  rw [mem_C] at hi
  have h1 := (hb i).2
  unfold cls at hi
  rw [ee_cast, ee_cast]
  interval_cases j <;> simp only at hi ⊢ <;> split_ifs at hi <;> (try norm_num at hi ⊢) <;>
    first | done | (constructor <;> linarith) | linarith

lemma pool_bounds {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ i ∈ C x 0, 0 ≤ x i ∧ x i ≤ 3 / 8 := by
  intro i hi
  rw [mem_C] at hi
  refine ⟨(hb i).1, ?_⟩
  unfold cls at hi
  split_ifs at hi with a1 <;> first | exact a1 | norm_num at hi

lemma prod_split (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∏ i, f (x i) = (∏ i ∈ C x 0, f (x i)) * (∏ i ∈ C x 1, f (x i)) * (∏ i ∈ C x 2, f (x i)) *
      (∏ i ∈ C x 3, f (x i)) * (∏ i ∈ C x 4, f (x i)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := range 5) (g := fun i => cls (x i))
    (fun i _ => mem_range.2 (cls_lt _))]
  simp [Finset.prod_range_succ, C]

lemma sum_split (x : Fin n → ℝ) :
    ∑ i, x i ^ 2 = mass x 0 + mass x 1 + mass x 2 + mass x 3 + mass x 4 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 5) (g := fun i => cls (x i))
    (fun i _ => mem_range.2 (cls_lt _))]
  simp [Finset.sum_range_succ, C, mass]

lemma mass_nonneg (x : Fin n → ℝ) (j : ℕ) : 0 ≤ mass x j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pool_mass {b : Box} {x : Fin n → ℝ} (h : Fits b x) :
    ((slo b : ℚ) : ℝ) ≤ mass x 0 ∧ mass x 0 ≤ ((shi b : ℚ) : ℝ) := by
  have hs := sum_split x
  rw [h.tot] at hs
  have l1 := h.lo 1 le_rfl (by norm_num); have l2 := h.lo 2 (by norm_num) (by norm_num)
  have l3 := h.lo 3 (by norm_num) (by norm_num); have l4 := h.lo 4 (by norm_num) le_rfl
  have u1 := h.hi 1 le_rfl (by norm_num); have u2 := h.hi 2 (by norm_num) (by norm_num)
  have u3 := h.hi 3 (by norm_num) (by norm_num); have u4 := h.hi 4 (by norm_num) le_rfl
  simp only [bl, bh] at l1 l2 l3 l4 u1 u2 u3 u4
  have h0 := mass_nonneg x 0
  constructor
  · unfold slo; push_cast; refine max_le h0 ?_; linarith
  · unfold shi; push_cast; linarith

/-- each cell product is its sign times its absolute value -/
lemma cell_prod_sign (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) (hj1 : 1 ≤ j) (hj2 : j ≤ 4)
    (S : Finset (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i ∈ S, ((ee (j - 1) : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((ee j : ℚ) : ℝ)) :
    ∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i) =
      ((sg k j : ℤ) : ℝ) ^ S.card * |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| := by
  have hsq : ((sg k j : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast sg_sq k j
  have hpt : ∀ i ∈ S, cos ((k : ℝ) * (π / 3) * x i) =
      ((sg k j : ℤ) : ℝ) * |cos ((k : ℝ) * (π / 3) * x i)| := by
    intro i hi
    have h := cell_sign_closed k j hk1 hk2 hj1 hj2 _ (hx i hi).1 (hx i hi).2
    have : |cos ((k : ℝ) * (π / 3) * x i)| = ((sg k j : ℤ) : ℝ) * cos ((k : ℝ) * (π / 3) * x i) := by
      rw [← abs_of_nonneg h, abs_mul]
      have : |((sg k j : ℤ) : ℝ)| = 1 := by
        have : sg k j = 1 ∨ sg k j = -1 := by
          unfold sg; split <;> (try split_ifs) <;> simp
        rcases this with h' | h' <;> rw [h'] <;> norm_num
      rw [this, one_mul]
    rw [this, ← mul_assoc, ← sq, hsq, one_mul]
  conv_lhs => rw [Finset.prod_congr rfl hpt]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.abs_prod]

lemma pool_prod_nonneg (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4) (S : Finset (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 3 / 8) :
    ∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i) = |∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i)| := by
  refine (abs_of_nonneg (Finset.prod_nonneg fun i hi => ?_)).symm
  have hp := pi_pos
  have hk : (k : ℝ) ≤ 4 := by exact_mod_cast hk2
  have h0 := (hx i hi).1
  have h1 := (hx i hi).2
  have hkx : (k : ℝ) * x i ≤ 3 / 2 := by nlinarith
  apply cos_nonneg_of_mem_Icc
  constructor
  · have : 0 ≤ (k : ℝ) * (π / 3) * x i := by positivity
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hkx hp.le]

lemma pool_prod_one (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ)
    (hs : ∑ i ∈ S, x i ^ 2 ≤ 0) : ∏ i ∈ S, cos ((k : ℝ) * (π / 3) * x i) = 1 := by
  have h0 : ∀ i ∈ S, x i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1
      (le_antisymm hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i hi
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact Finset.prod_eq_one fun i hi => by rw [h0 i hi, mul_zero, cos_zero]

lemma cellLBo_nonneg (k j N : ℕ) (mlo mhi : ℚ) : 0 ≤ cellLBo k j N mlo mhi := by
  unfold cellLBo cellLB
  split_ifs
  · norm_num
  · -- the loop keeps nonnegativity
    have key : ∀ P acc, 0 ≤ acc → 0 ≤ cellLBAux k N (ee (j - 1)) (ee j) (ptLo k (ee (j - 1)))
        (ptLo k (ee j)) mlo mhi P acc := by
      intro P
      induction P with
      | zero => intro acc h; simpa [cellLBAux] using h
      | succ P ih =>
        intro acc h
        simp only [cellLBAux]
        split_ifs
        · exact ih _ (le_min h (rdn_nonneg (mul_nonneg (rdn_nonneg (mul_nonneg
            (powDn_nonneg (ptLo_nonneg _ _) _) (powDn_nonneg (ptLo_nonneg _ _) _))) (infAbs_nonneg _))))
        · exact ih _ h
    exact key _ _ zero_le_one

noncomputable def Fval (x : Fin n → ℝ) : ℝ :=
  4 + ((cc 0 : ℚ) : ℝ) + ∑ k ∈ range 6, ((cc (k + 1) : ℚ) : ℝ) *
    ∏ i, cos (((k + 1 : ℕ) : ℝ) * (π / 3) * x i)

theorem termK_sound {b : Box} {x : Fin n → ℝ} (h : Fits b x) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 6) :
    ((cc k : ℚ) : ℝ) * ∏ i, cos ((k : ℝ) * (π / 3) * x i) ≤ ((termK k b : ℚ) : ℝ) := by
  set f : ℝ → ℝ := fun t => cos ((k : ℝ) * (π / 3) * t)
  have hsplit := prod_split x f
  simp only [f] at hsplit
  set P0 := ∏ i ∈ C x 0, cos ((k : ℝ) * (π / 3) * x i)
  set P1 := ∏ i ∈ C x 1, cos ((k : ℝ) * (π / 3) * x i)
  set P2 := ∏ i ∈ C x 2, cos ((k : ℝ) * (π / 3) * x i)
  set P3 := ∏ i ∈ C x 3, cos ((k : ℝ) * (π / 3) * x i)
  set P4 := ∏ i ∈ C x 4, cos ((k : ℝ) * (π / 3) * x i)
  have hb1 := cell_bounds h.bnd 1 le_rfl (by norm_num)
  have hb2 := cell_bounds h.bnd 2 (by norm_num) (by norm_num)
  have hb3 := cell_bounds h.bnd 3 (by norm_num) (by norm_num)
  have hb4 := cell_bounds h.bnd 4 (by norm_num) le_rfl
  have hp0 := pool_bounds h.bnd
  have hm0 := pool_mass h
  have c1 := h.cnt 1 le_rfl (by norm_num); have c2 := h.cnt 2 (by norm_num) (by norm_num)
  have c3 := h.cnt 3 (by norm_num) (by norm_num); have c4 := h.cnt 4 (by norm_num) le_rfl
  have l1 := h.lo 1 le_rfl (by norm_num); have l2 := h.lo 2 (by norm_num) (by norm_num)
  have l3 := h.lo 3 (by norm_num) (by norm_num); have l4 := h.lo 4 (by norm_num) le_rfl
  have u1 := h.hi 1 le_rfl (by norm_num); have u2 := h.hi 2 (by norm_num) (by norm_num)
  have u3 := h.hi 3 (by norm_num) (by norm_num); have u4 := h.hi 4 (by norm_num) le_rfl
  simp only [bn, bl, bh, mass] at c1 c2 c3 c4 l1 l2 l3 l4 u1 u2 u3 u4
  simp only [mass] at hm0
  -- upper bounds on the absolute values
  have U1 := cellUBo_sound k 1 hk1 hk2 le_rfl (by norm_num) _ x hb1 _ _ l1 u1
  have U2 := cellUBo_sound k 2 hk1 hk2 (by norm_num) (by norm_num) _ x hb2 _ _ l2 u2
  have U3 := cellUBo_sound k 3 hk1 hk2 (by norm_num) (by norm_num) _ x hb3 _ _ l3 u3
  have U4 := cellUBo_sound k 4 hk1 hk2 (by norm_num) le_rfl _ x hb4 _ _ l4 u4
  have U0 := poolUB_sound k hk1 hk2 _ x hp0 _ hm0.1
  rw [c1] at U1; rw [c2] at U2; rw [c3] at U3; rw [c4] at U4
  have A0 := abs_nonneg P0; have A1 := abs_nonneg P1; have A2 := abs_nonneg P2
  have A3 := abs_nonneg P3; have A4 := abs_nonneg P4
  have habs : |∏ i, cos ((k : ℝ) * (π / 3) * x i)| = |P1| * |P2| * |P3| * |P4| * |P0| := by
    rw [hsplit]; simp only [abs_mul]; ring
  unfold termK
  simp only
  by_cases hcase : (k ≤ 4 ∨ shi b ≤ 0) ∧ cc k * (sgnProd k b : ℚ) < 0
  · -- lower branch: the sign is known
    rw [if_pos hcase]
    obtain ⟨hk4, hneg⟩ := hcase
    have hP0 : P0 = |P0| := by
      rcases hk4 with hk4 | hsh
      · exact pool_prod_nonneg k hk1 hk4 _ x hp0
      · have : mass x 0 ≤ 0 := hm0.2.trans (by exact_mod_cast hsh)
        have h1 : P0 = 1 := pool_prod_one k _ x (by simpa [mass] using this)
        rw [h1, abs_one]
    have hP1 : P1 = ((sg k 1 : ℤ) : ℝ) ^ b.n1 * |P1| := by
      rw [← c1]; exact cell_prod_sign k 1 hk1 hk2 le_rfl (by norm_num) _ x hb1
    have hP2 : P2 = ((sg k 2 : ℤ) : ℝ) ^ b.n2 * |P2| := by
      rw [← c2]; exact cell_prod_sign k 2 hk1 hk2 (by norm_num) (by norm_num) _ x hb2
    have hP3 : P3 = ((sg k 3 : ℤ) : ℝ) ^ b.n3 * |P3| := by
      rw [← c3]; exact cell_prod_sign k 3 hk1 hk2 (by norm_num) (by norm_num) _ x hb3
    have hP4 : P4 = ((sg k 4 : ℤ) : ℝ) ^ b.n4 * |P4| := by
      rw [← c4]; exact cell_prod_sign k 4 hk1 hk2 (by norm_num) le_rfl _ x hb4
    have hexp : P0 * P1 * P2 * P3 * P4 = |P0| * (((sg k 1 : ℤ) : ℝ) ^ b.n1 * |P1|) *
        (((sg k 2 : ℤ) : ℝ) ^ b.n2 * |P2|) * (((sg k 3 : ℤ) : ℝ) ^ b.n3 * |P3|) *
        (((sg k 4 : ℤ) : ℝ) ^ b.n4 * |P4|) := by
      rw [← hP0, ← hP1, ← hP2, ← hP3, ← hP4]
    have hprod : ∏ i, cos ((k : ℝ) * (π / 3) * x i) =
        ((sgnProd k b : ℤ) : ℝ) * (|P1| * |P2| * |P3| * |P4| * |P0|) := by
      rw [hsplit, hexp]; unfold sgnProd; push_cast; ring
    have L1 := cellLBo_sound k 1 hk1 hk2 le_rfl (by norm_num) _ x hb1 _ _ l1 u1
    have L2 := cellLBo_sound k 2 hk1 hk2 (by norm_num) (by norm_num) _ x hb2 _ _ l2 u2
    have L3 := cellLBo_sound k 3 hk1 hk2 (by norm_num) (by norm_num) _ x hb3 _ _ l3 u3
    have L4 := cellLBo_sound k 4 hk1 hk2 (by norm_num) le_rfl _ x hb4 _ _ l4 u4
    rw [c1] at L1; rw [c2] at L2; rw [c3] at L3; rw [c4] at L4
    have N1 := cellLBo_nonneg k 1 b.n1 b.l1 b.h1
    have N2 := cellLBo_nonneg k 2 b.n2 b.l2 b.h2
    have N3 := cellLBo_nonneg k 3 b.n3 b.l3 b.h3
    have N4 := cellLBo_nonneg k 4 b.n4 b.l4 b.h4
    -- the pool factor
    have L0 : (((if k ≤ 4 then poolLB k (slo b) (shi b) else 1) : ℚ) : ℝ) ≤ |P0| := by
      by_cases hk4' : k ≤ 4
      · rw [if_pos hk4']; exact poolLB_sound k hk1 hk4' _ x hp0 _ _ hm0.1 hm0.2
      · rw [if_neg hk4']
        rcases hk4 with hk4 | hsh
        · exact absurd hk4 hk4'
        · have : mass x 0 ≤ 0 := hm0.2.trans (by exact_mod_cast hsh)
          have h1 : P0 = 1 := pool_prod_one k _ x (by simpa [mass] using this)
          rw [h1, abs_one, Rat.cast_one]
    have N0 : (0 : ℚ) ≤ (if k ≤ 4 then poolLB k (slo b) (shi b) else 1) := by
      split_ifs
      · exact poolLB_nonneg _ _ _
      · norm_num
    have hlb : ((rdn (rdn (rdn (rdn (cellLBo k 1 b.n1 b.l1 b.h1 * cellLBo k 2 b.n2 b.l2 b.h2) *
        cellLBo k 3 b.n3 b.l3 b.h3) * cellLBo k 4 b.n4 b.l4 b.h4) *
        (if k ≤ 4 then poolLB k (slo b) (shi b) else 1)) : ℚ) : ℝ) ≤
        |P1| * |P2| * |P3| * |P4| * |P0| := by
      apply rdn_le'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ L0 (Rat.cast_nonneg.2 N0) (by positivity)
      apply rdn_le'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ L4 (Rat.cast_nonneg.2 N4) (by positivity)
      apply rdn_le'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ L3 (Rat.cast_nonneg.2 N3) (by positivity)
      apply rdn_le'; rw [Rat.cast_mul]
      exact mul_le_mul L1 L2 (Rat.cast_nonneg.2 N2) A1
    have hneg' : ((cc k : ℚ) : ℝ) * ((sgnProd k b : ℤ) : ℝ) ≤ 0 := by
      have : ((cc k * (sgnProd k b : ℚ) : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
      push_cast at this; linarith
    rw [hprod]
    calc ((cc k : ℚ) : ℝ) * (((sgnProd k b : ℤ) : ℝ) * (|P1| * |P2| * |P3| * |P4| * |P0|))
        = (((cc k : ℚ) : ℝ) * ((sgnProd k b : ℤ) : ℝ)) * (|P1| * |P2| * |P3| * |P4| * |P0|) := by ring
      _ ≤ (((cc k : ℚ) : ℝ) * ((sgnProd k b : ℤ) : ℝ)) * _ := mul_le_mul_of_nonpos_left hlb hneg'
      _ = _ := by push_cast; ring
  · -- upper branch
    rw [if_neg hcase]
    have hub : |P1| * |P2| * |P3| * |P4| * |P0| ≤
        ((rup (rup (rup (rup (cellUBo k 1 b.n1 b.l1 b.h1 * cellUBo k 2 b.n2 b.l2 b.h2) *
        cellUBo k 3 b.n3 b.l3 b.h3) * cellUBo k 4 b.n4 b.l4 b.h4) * poolUB k (slo b)) : ℚ) : ℝ) := by
      apply le_rup'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ U0 A0 ?_
      swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2| * |P3| * |P4|).trans (by
        apply le_rup'; rw [Rat.cast_mul]
        refine mul_le_mul ?_ U4 A4 ?_
        swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2| * |P3|).trans (by
          apply le_rup'; rw [Rat.cast_mul]
          refine mul_le_mul ?_ U3 A3 ?_
          swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2|).trans (by
            apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
          apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
        apply le_rup'; rw [Rat.cast_mul]
        refine mul_le_mul ?_ U3 A3 ?_
        swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2|).trans (by
          apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
        apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
      apply le_rup'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ U4 A4 ?_
      swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2| * |P3|).trans (by
        apply le_rup'; rw [Rat.cast_mul]
        refine mul_le_mul ?_ U3 A3 ?_
        swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2|).trans (by
          apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
        apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
      apply le_rup'; rw [Rat.cast_mul]
      refine mul_le_mul ?_ U3 A3 ?_
      swap; exact (by positivity : (0:ℝ) ≤ |P1| * |P2|).trans (by
        apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1))
      apply le_rup'; rw [Rat.cast_mul]; exact mul_le_mul U1 U2 A2 (A1.trans U1)
    rw [Rat.cast_mul, qa_eq, Rat.cast_abs]
    calc ((cc k : ℚ) : ℝ) * ∏ i, cos ((k : ℝ) * (π / 3) * x i)
        ≤ |((cc k : ℚ) : ℝ)| * |∏ i, cos ((k : ℝ) * (π / 3) * x i)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := by rw [habs]; exact mul_le_mul_of_nonneg_left hub (abs_nonneg _)


theorem boxBound_sound {b : Box} {x : Fin n → ℝ} (h : Fits b x) : Fval x ≤ ((boxBound b : ℚ) : ℝ) := by
  have t1 := termK_sound h 1 le_rfl (by norm_num)
  have t2 := termK_sound h 2 (by norm_num) (by norm_num)
  have t3 := termK_sound h 3 (by norm_num) (by norm_num)
  have t4 := termK_sound h 4 (by norm_num) (by norm_num)
  have t5 := termK_sound h 5 (by norm_num) (by norm_num)
  have t6 := termK_sound h 6 (by norm_num) le_rfl
  unfold Fval boxBound
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast at t1 t2 t3 t4 t5 t6 ⊢
  norm_num at t1 t2 t3 t4 t5 t6 ⊢
  linarith

structure Facts (b : Box) (x : Fin n → ℝ) : Prop where
  n1 : (C x 1).card = b.n1
  n2 : (C x 2).card = b.n2
  n3 : (C x 3).card = b.n3
  n4 : (C x 4).card = b.n4
  l1 : ((b.l1 : ℚ) : ℝ) ≤ mass x 1
  l2 : ((b.l2 : ℚ) : ℝ) ≤ mass x 2
  l3 : ((b.l3 : ℚ) : ℝ) ≤ mass x 3
  l4 : ((b.l4 : ℚ) : ℝ) ≤ mass x 4
  h1 : mass x 1 ≤ ((b.h1 : ℚ) : ℝ)
  h2 : mass x 2 ≤ ((b.h2 : ℚ) : ℝ)
  h3 : mass x 3 ≤ ((b.h3 : ℚ) : ℝ)
  h4 : mass x 4 ≤ ((b.h4 : ℚ) : ℝ)

lemma Fits.facts {b : Box} {x : Fin n → ℝ} (h : Fits b x) : Facts b x :=
  ⟨h.cnt 1 le_rfl (by norm_num), h.cnt 2 (by norm_num) (by norm_num),
    h.cnt 3 (by norm_num) (by norm_num), h.cnt 4 (by norm_num) le_rfl,
    h.lo 1 le_rfl (by norm_num), h.lo 2 (by norm_num) (by norm_num),
    h.lo 3 (by norm_num) (by norm_num), h.lo 4 (by norm_num) le_rfl,
    h.hi 1 le_rfl (by norm_num), h.hi 2 (by norm_num) (by norm_num),
    h.hi 3 (by norm_num) (by norm_num), h.hi 4 (by norm_num) le_rfl⟩

lemma fits_of {b : Box} {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : ∑ i, x i ^ 2 = 4)
    (h : Facts b x) : Fits b x where
  bnd := hb
  tot := ht
  cnt j hj1 hj2 := by
    interval_cases j
    exacts [h.n1, h.n2, h.n3, h.n4]
  lo j hj1 hj2 := by
    interval_cases j
    exacts [h.l1, h.l2, h.l3, h.l4]
  hi j hj1 hj2 := by
    interval_cases j
    exacts [h.h1, h.h2, h.h3, h.h4]

lemma discard_false {b : Box} {x : Fin n → ℝ} (h : Fits b x)
    (hβ : (3 / 2 : ℝ) < mass x 2 + mass x 3 + mass x 4) : discard b = false := by
  have F := h.facts
  have hs := sum_split x
  rw [h.tot] at hs
  have h0 := mass_nonneg x 0
  unfold discard
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  constructor
  · have : ((b.l1 + b.l2 + b.l3 + b.l4 : ℚ) : ℝ) ≤ 4 := by
      push_cast; linarith [F.l1, F.l2, F.l3, F.l4]
    exact_mod_cast this
  · have : (((3 / 2 : ℚ)) : ℝ) ≤ ((b.h2 + b.h3 + b.h4 : ℚ) : ℝ) := by
      push_cast; linarith [F.h2, F.h3, F.h4]
    exact Rat.cast_le.1 this

lemma split_fits {b : Box} {x : Fin n → ℝ} (h : Fits b x) :
    Fits (split b).1 x ∨ Fits (split b).2 x := by
  have F := h.facts
  unfold split
  simp only
  split_ifs
  · rcases le_total (mass x 1) ((((b.l1 + b.h1) / 2 : ℚ)) : ℝ) with c | c
    · exact Or.inl (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, F.l3, F.l4, c, F.h2, F.h3, F.h4⟩)
    · exact Or.inr (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, c, F.l2, F.l3, F.l4, F.h1, F.h2, F.h3, F.h4⟩)
  · rcases le_total (mass x 2) ((((b.l2 + b.h2) / 2 : ℚ)) : ℝ) with c | c
    · exact Or.inl (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, F.l3, F.l4, F.h1, c, F.h3, F.h4⟩)
    · exact Or.inr (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, c, F.l3, F.l4, F.h1, F.h2, F.h3, F.h4⟩)
  · rcases le_total (mass x 3) ((((b.l3 + b.h3) / 2 : ℚ)) : ℝ) with c | c
    · exact Or.inl (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, F.l3, F.l4, F.h1, F.h2, c, F.h4⟩)
    · exact Or.inr (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, c, F.l4, F.h1, F.h2, F.h3, F.h4⟩)
  · rcases le_total (mass x 4) ((((b.l4 + b.h4) / 2 : ℚ)) : ℝ) with c | c
    · exact Or.inl (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, F.l3, F.l4, F.h1, F.h2, F.h3, c⟩)
    · exact Or.inr (fits_of h.bnd h.tot ⟨F.n1, F.n2, F.n3, F.n4, F.l1, F.l2, F.l3, c, F.h1, F.h2, F.h3, F.h4⟩)

theorem bb_sound (thr : ℚ) {x : Fin n → ℝ} (hβ : (3 / 2 : ℝ) < mass x 2 + mass x 3 + mass x 4) :
    ∀ fuel b, Fits b x → (bb thr fuel b).1 = true → Fval x < ((thr : ℚ) : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b h hbb
    simp only [bb, discard_false h hβ, Bool.false_or, decide_eq_true_eq] at hbb
    exact (boxBound_sound h).trans_lt (by exact_mod_cast hbb)
  | succ fuel ih =>
    intro b h hbb
    simp only [bb, discard_false h hβ, Bool.false_eq_true, if_false] at hbb
    split_ifs at hbb with h1 h2
    · exact (boxBound_sound h).trans_lt (by exact_mod_cast h1)
    · rcases split_fits h with hs | hs
      · exact ih _ hs h2
      · exact ih _ hs hbb

/-! ### the initial boxes -/

lemma mass_le_four {x : Fin n → ℝ} (ht : ∑ i, x i ^ 2 = 4) (j : ℕ) (hj : j < 5) : mass x j ≤ 4 := by
  have hs := sum_split x
  rw [ht] at hs
  have := mass_nonneg x 0; have := mass_nonneg x 1; have := mass_nonneg x 2
  have := mass_nonneg x 3; have := mass_nonneg x 4
  interval_cases j <;> linarith

lemma mass_bounds {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 4) :
    ((C x j).card : ℝ) * ((ee (j - 1) : ℚ) : ℝ) ^ 2 ≤ mass x j ∧
      mass x j ≤ ((C x j).card : ℝ) * ((ee j : ℚ) : ℝ) ^ 2 := by
  have hc := cell_bounds hb j hj1 hj2
  have h0 := ee_nonneg (j - 1)
  constructor
  · have := Finset.card_nsmul_le_sum (C x j) (fun i => x i ^ 2) _
      (fun i hi => pow_le_pow_left₀ h0 (hc i hi).1 2)
    simpa [nsmul_eq_mul, mass] using this
  · have := Finset.sum_le_card_nsmul (C x j) (fun i => x i ^ 2) _
      (fun i hi => pow_le_pow_left₀ ((h0.trans (hc i hi).1)) (hc i hi).2 2)
    simpa [nsmul_eq_mul, mass] using this

theorem box0_fits {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : ∑ i, x i ^ 2 = 4)
    (hL : (C x 4).card = 4 → mass x 4 < 23 / 6) :
    Fits (box0 (C x 1).card (C x 2).card (C x 3).card (C x 4).card) x := by
  have m1 := mass_bounds hb 1 le_rfl (by norm_num)
  have m2 := mass_bounds hb 2 (by norm_num) (by norm_num)
  have m3 := mass_bounds hb 3 (by norm_num) (by norm_num)
  have m4 := mass_bounds hb 4 (by norm_num) le_rfl
  have f1 := mass_le_four ht 1 (by norm_num); have f2 := mass_le_four ht 2 (by norm_num)
  have f3 := mass_le_four ht 3 (by norm_num); have f4 := mass_le_four ht 4 (by norm_num)
  simp only [ee_cast] at m1 m2 m3 m4
  norm_num at m1 m2 m3 m4
  refine fits_of hb ht ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [box0] <;>
    push_cast
  · linarith
  · linarith
  · linarith
  · linarith
  · exact le_min (by linarith) f1
  · exact le_min (by linarith) f2
  · exact le_min (by linarith) f3
  · split_ifs with h4
    · have := hL h4; norm_num at this ⊢; linarith
    · rw [Rat.cast_min]; push_cast; exact le_min (by linarith) f4

lemma counts_le {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : ∑ i, x i ^ 2 = 4) :
    (C x 1).card < 29 ∧ (C x 2).card < 17 ∧ (C x 3).card < 8 ∧ (C x 4).card < 5 := by
  have m1 := mass_bounds hb 1 le_rfl (by norm_num)
  have m2 := mass_bounds hb 2 (by norm_num) (by norm_num)
  have m3 := mass_bounds hb 3 (by norm_num) (by norm_num)
  have m4 := mass_bounds hb 4 (by norm_num) le_rfl
  have f1 := mass_le_four ht 1 (by norm_num); have f2 := mass_le_four ht 2 (by norm_num)
  have f3 := mass_le_four ht 3 (by norm_num); have f4 := mass_le_four ht 4 (by norm_num)
  simp only [ee_cast] at m1 m2 m3 m4
  norm_num at m1 m2 m3 m4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((C x 1).card : ℝ) < 29 := by linarith
    exact_mod_cast this
  · have : ((C x 2).card : ℝ) < 17 := by linarith
    exact_mod_cast this
  · have : ((C x 3).card : ℝ) < 8 := by linarith
    exact_mod_cast this
  · have : ((C x 4).card : ℝ) < 5 := by linarith
    exact_mod_cast this

/-- the full middle-regime certificate: every count vector passes at threshold `3/2` -/
def checkAll : Bool :=
  (List.range 29).all fun n1 => (List.range 17).all fun n2 => (List.range 8).all fun n3 =>
    (List.range 5).all fun n4 => (checkN (3 / 2) n1 n2 n3 n4).1

/-- Middle regime, conditional on the certificate `checkAll = true`. -/
theorem middle_of_check (hc : checkAll = true) {x : Fin n → ℝ} (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ht : ∑ i, x i ^ 2 = 4) (hβ : (3 / 2 : ℝ) < mass x 2 + mass x 3 + mass x 4)
    (hL : (C x 4).card = 4 → mass x 4 < 23 / 6) : Fval x < 3 / 2 := by
  obtain ⟨c1, c2, c3, c4⟩ := counts_le hb ht
  have hcN : (checkN (3 / 2) (C x 1).card (C x 2).card (C x 3).card (C x 4).card).1 = true := by
    unfold checkAll at hc
    simp only [List.all_eq_true, List.mem_range] at hc
    exact hc _ c1 _ c2 _ c3 _ c4
  have := bb_sound (3 / 2) hβ DEPTH _ (box0_fits hb ht hL) hcN
  have e : (((3 / 2 : ℚ)) : ℝ) = 3 / 2 := by norm_num
  rwa [e] at this
end HCert
