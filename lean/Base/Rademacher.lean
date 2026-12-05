import Base.Defs

/-!
# Elementary facts about Rademacher sums (finite averages over sign vectors)
-/

open Finset Real

namespace Hamming

variable {n : ℕ}

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl
lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp
lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp
lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp

lemma Esign_add (f g : (Fin n → Bool) → ℝ) :
    Esign (fun ε => f ε + g ε) = Esign f + Esign g := by
  simp [Esign, sum_add_distrib, add_div]

lemma Esign_sub (f g : (Fin n → Bool) → ℝ) :
    Esign (fun ε => f ε - g ε) = Esign f - Esign g := by
  simp [Esign, sum_sub_distrib, sub_div]

lemma Esign_const_mul (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    Esign (fun ε => c * f ε) = c * Esign f := by
  simp [Esign, ← mul_sum, mul_div_assoc]

lemma Esign_mul_const (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    Esign (fun ε => f ε * c) = Esign f * c := by
  simp_rw [mul_comm _ c]; exact Esign_const_mul c f

lemma Esign_const (c : ℝ) : Esign (n := n) (fun _ => c) = c := by
  simp [Esign]

lemma Esign_mono {f g : (Fin n → Bool) → ℝ} (h : ∀ ε, f ε ≤ g ε) : Esign f ≤ Esign g := by
  unfold Esign
  exact div_le_div_of_nonneg_right (sum_le_sum fun ε _ => h ε) (by positivity)

lemma Esign_nonneg {f : (Fin n → Bool) → ℝ} (h : ∀ ε, 0 ≤ f ε) : 0 ≤ Esign f := by
  have := Esign_mono (f := fun _ => (0:ℝ)) (g := f) h
  simpa [Esign_const] using this

lemma Esign_equiv (e : (Fin n → Bool) ≃ (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    Esign (fun ε => f (e ε)) = Esign f := by
  simp only [Esign]
  rw [Equiv.sum_comp e f]

lemma Esign_cons (f : (Fin (n + 1) → Bool) → ℝ) :
    Esign f = (Esign (fun ε => f (Fin.cons true ε)) + Esign (fun ε => f (Fin.cons false ε))) / 2 := by
  simp only [Esign]
  have h1 : ∑ ε, f ε = ∑ p : Bool × (Fin n → Bool), f (Fin.consEquiv (fun _ => Bool) p) :=
    (Equiv.sum_comp (Fin.consEquiv (fun _ => Bool)) f).symm
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]
  rw [pow_succ]
  field_simp

lemma rsum_cons (a : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    rsum a (Fin.cons b ε) = sgn b * a 0 + rsum (Fin.tail a) ε := by
  simp [rsum, Fin.sum_univ_succ, Fin.tail]

lemma rsum_zero (a : Fin 0 → ℝ) (ε : Fin 0 → Bool) : rsum a ε = 0 := by simp [rsum]

lemma Esign_zero (f : (Fin 0 → Bool) → ℝ) : Esign f = f (fun i => i.elim0) := by
  simp only [Esign, pow_zero, div_one]
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

/-- independence: the expectation of a product of functions of distinct signs -/
lemma Esign_prod (f : Fin n → Bool → ℝ) :
    Esign (fun ε => ∏ i, f i (ε i)) = ∏ i, (f i true + f i false) / 2 := by
  induction n with
  | zero => simp [Esign_zero]
  | succ n ih =>
    rw [Esign_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Esign_const_mul, Esign_const_mul, ih (fun i => f i.succ)]
    ring

/-- characteristic function: `E cos(c + t X) = cos c · Π cos(t a_i)` -/
lemma Esign_cos_add (t : ℝ) (a : Fin n → ℝ) (c : ℝ) :
    Esign (fun ε => cos (c + t * rsum a ε)) = cos c * ∏ i, cos (t * a i) := by
  induction n generalizing c with
  | zero => simp [Esign_zero, rsum_zero]
  | succ n ih =>
    rw [Esign_cons]
    simp only [rsum_cons, sgn_true, sgn_false]
    have e1 : ∀ ε, cos (c + t * (1 * a 0 + rsum (Fin.tail a) ε)) =
        cos ((c + t * a 0) + t * rsum (Fin.tail a) ε) := fun ε => by ring_nf
    have e2 : ∀ ε, cos (c + t * (-1 * a 0 + rsum (Fin.tail a) ε)) =
        cos ((c - t * a 0) + t * rsum (Fin.tail a) ε) := fun ε => by ring_nf
    simp only [e1, e2, ih]
    rw [Fin.prod_univ_succ, cos_add, cos_sub]
    simp only [Fin.tail]
    ring

lemma Esign_cos (t : ℝ) (a : Fin n → ℝ) :
    Esign (fun ε => cos (t * rsum a ε)) = ∏ i, cos (t * a i) := by
  have := Esign_cos_add t a 0
  simpa using this

lemma Esign_rsum (a : Fin n → ℝ) : Esign (fun ε => rsum a ε) = 0 := by
  induction n with
  | zero => simp [Esign_zero, rsum_zero]
  | succ n ih =>
    rw [Esign_cons]
    simp only [rsum_cons, sgn_true, sgn_false]
    rw [Esign_add, Esign_add, Esign_const, Esign_const, ih]
    ring

lemma Esign_rsum_sq (a : Fin n → ℝ) : Esign (fun ε => rsum a ε ^ 2) = ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [Esign_zero, rsum_zero]
  | succ n ih =>
    rw [Esign_cons]
    simp only [rsum_cons, sgn_true, sgn_false]
    have e : ∀ (s : ℝ) ε, (s * a 0 + rsum (Fin.tail a) ε) ^ 2 =
        s ^ 2 * a 0 ^ 2 + (2 * s * a 0) * rsum (Fin.tail a) ε + rsum (Fin.tail a) ε ^ 2 :=
      fun s ε => by ring
    simp only [e]
    rw [Esign_add, Esign_add, Esign_add, Esign_add, Esign_const, Esign_const, Esign_const_mul,
      Esign_const_mul, Esign_rsum, ih, Fin.sum_univ_succ]
    simp only [Fin.tail]
    ring

/-- the moment generating function -/
lemma Esign_exp (l : ℝ) (a : Fin n → ℝ) :
    Esign (fun ε => exp (l * rsum a ε)) = ∏ i, cosh (l * a i) := by
  have : ∀ ε : Fin n → Bool, exp (l * rsum a ε) = ∏ i, (fun i b => exp (l * (sgn b * a i))) i (ε i) := by
    intro ε
    simp only [rsum, mul_sum, exp_sum]
  simp only [this]
  refine (Esign_prod (fun i b => exp (l * (sgn b * a i)))).trans ?_
  congr 1; ext i
  simp [cosh_eq]

/-- global sign flip -/
def flipAll : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ε i := !ε i
  invFun ε i := !ε i
  left_inv ε := by ext; simp
  right_inv ε := by ext; simp

lemma rsum_flipAll (a : Fin n → ℝ) (ε : Fin n → Bool) : rsum a (flipAll ε) = - rsum a ε := by
  simp [rsum, flipAll, sgn_not, sum_neg_distrib]

lemma Esign_flip_rsum (a : Fin n → ℝ) (f : ℝ → ℝ) :
    Esign (fun ε => f (- rsum a ε)) = Esign (fun ε => f (rsum a ε)) := by
  have := Esign_equiv (flipAll (n := n)) (fun ε => f (rsum a ε))
  simpa [rsum_flipAll] using this

lemma hinge_eq (u : ℝ) : hinge u = max (u - 3) 0 + max (-u - 3) 0 := by
  unfold hinge
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; simp only [max_def]; split_ifs <;> linarith
  · rw [abs_of_nonpos h]; simp only [max_def]; split_ifs <;> linarith

/-- `E (X - 3)_+ = E h(X) / 2` by symmetry -/
lemma Esign_pos_part (a : Fin n → ℝ) :
    Esign (fun ε => max (rsum a ε - 3) 0) = Esign (fun ε => hinge (rsum a ε)) / 2 := by
  simp only [hinge_eq]
  rw [Esign_add, Esign_flip_rsum a (fun u => max (u - 3) 0)]
  ring

/-- sign-vector map turning `a` into `|a|` -/
noncomputable def absFlip (a : Fin n → ℝ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ε i := if a i < 0 then !ε i else ε i
  invFun ε i := if a i < 0 then !ε i else ε i
  left_inv ε := by ext i; by_cases h : a i < 0 <;> simp [h]
  right_inv ε := by ext i; by_cases h : a i < 0 <;> simp [h]

lemma rsum_absFlip (a : Fin n → ℝ) (ε : Fin n → Bool) :
    rsum (fun i => |a i|) (absFlip a ε) = rsum a ε := by
  simp only [rsum, absFlip, Equiv.coe_fn_mk]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a i < 0
  · simp [h, abs_of_neg h, sgn_not]
  · simp [h, abs_of_nonneg (not_lt.1 h)]

/-- the distribution of `X` only depends on `|a_i|` -/
lemma Esign_abs (a : Fin n → ℝ) (f : ℝ → ℝ) :
    Esign (fun ε => f (rsum (fun i => |a i|) ε)) = Esign (fun ε => f (rsum a ε)) := by
  rw [← Esign_equiv (absFlip a) (fun ε => f (rsum (fun i => |a i|) ε))]
  simp [rsum_absFlip]

/-- the distribution of `X` is invariant under permuting the coefficients -/
lemma Esign_perm (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (f : ℝ → ℝ) :
    Esign (fun ε => f (rsum (fun i => a (σ i)) ε)) = Esign (fun ε => f (rsum a ε)) := by
  rw [← Esign_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) (fun ε => f (rsum a ε))]
  congr 1; ext ε
  congr 1
  show ∑ i, sgn (ε i) * a (σ i) = ∑ i, sgn (ε (σ.symm i)) * a i
  rw [← Equiv.sum_comp σ (fun i => sgn (ε (σ.symm i)) * a i)]
  simp

end Hamming
