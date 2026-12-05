import Base.Rademacher

/-!
# The near-extremal regime (Theorem 4.2 of the paper)

If some four coordinates carry variance `≥ 23/6`, then `E h(X) ≤ 1/8`, with equality only for the
extremal configuration.  The Hoeffding step is replaced by the slightly stronger elementary bound
`E (Y - c)_+ ≤ (s/c) e^{-1-c²/(2s)}` (exponential Markov with `λ = c/s`).
-/

open Finset Real

namespace Hamming

variable {m n : ℕ}

/-- splitting the signs into the first `k` and the last `m` -/
lemma Esign_append {k : ℕ} (x : Fin k → ℝ) (b : Fin m → ℝ) (F : ℝ → ℝ) :
    Esign (fun ε => F (rsum (Fin.append x b) ε)) =
      Esign (fun η => Esign (fun ζ => F (rsum x η + rsum b ζ))) := by
  simp only [Esign]
  rw [← Equiv.sum_comp (Fin.appendEquiv k m), Fintype.sum_prod_type]
  have hr : ∀ η ζ, rsum (Fin.append x b) (Fin.appendEquiv k m (η, ζ)) = rsum x η + rsum b ζ := by
    intro η ζ
    simp [rsum, Fin.sum_univ_add, Fin.appendEquiv_apply]
  simp only [hr, ← sum_div]
  rw [pow_add, div_div, mul_comm ((2:ℝ) ^ m)]

/-- expectation over four signs as an explicit 16-term average -/
lemma Esign_four (F : (Fin 4 → Bool) → ℝ) :
    Esign F = (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, F ![b0, b1, b2, b3]) / 16 := by
  rw [Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons,
    Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons, Esign_cons,
    Esign_cons]
  simp only [Esign_zero, Fintype.sum_bool]
  have e : ∀ b0 b1 b2 b3 : Bool, (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 (Fin.cons b3
      (fun i : Fin 0 => i.elim0) : Fin 1 → Bool) : Fin 2 → Bool) : Fin 3 → Bool) : Fin 4 → Bool) =
      ![b0, b1, b2, b3] := by
    intro b0 b1 b2 b3; ext i; fin_cases i <;> rfl
  simp only [e]
  ring

lemma rsum_four (x : Fin 4 → ℝ) (b0 b1 b2 b3 : Bool) :
    rsum x ![b0, b1, b2, b3] = sgn b0 * x 0 + sgn b1 * x 1 + sgn b2 * x 2 + sgn b3 * x 3 := by
  simp [rsum, Fin.sum_univ_four]

/-- `g(c) = E (Y - c)_+` -/
noncomputable def gY (b : Fin m → ℝ) (c : ℝ) : ℝ := Esign (fun ζ => max (rsum b ζ - c) 0)

lemma gY_anti (b : Fin m → ℝ) {c c' : ℝ} (h : c ≤ c') : gY b c' ≤ gY b c :=
  Esign_mono fun ζ => max_le_max (by linarith) le_rfl

lemma gY_nonneg (b : Fin m → ℝ) (c : ℝ) : 0 ≤ gY b c :=
  Esign_nonneg fun ζ => le_max_right _ _

/-- `g(c) = -c + g(-c)` -/
lemma gY_refl (b : Fin m → ℝ) (c : ℝ) : gY b c = -c + gY b (-c) := by
  have h1 : ∀ ζ, max (rsum b ζ - c) 0 = (rsum b ζ - c) + max (-rsum b ζ - -c) 0 := by
    intro ζ; simp only [max_def]; split_ifs <;> linarith
  unfold gY
  simp only [h1]
  rw [Esign_add, Esign_sub, Esign_rsum, Esign_const,
    Esign_flip_rsum b (fun u => max (u - -c) 0)]
  ring

/-- conditioning: `E h(ℓ + Y) = g(3 - ℓ) + g(3 + ℓ)` -/
lemma Esign_hinge_shift (b : Fin m → ℝ) (l : ℝ) :
    Esign (fun ζ => hinge (l + rsum b ζ)) = gY b (3 - l) + gY b (3 + l) := by
  simp only [hinge_eq]
  rw [Esign_add]
  unfold gY
  congr 1
  · congr 1; ext ζ; congr 1; ring
  · rw [← Esign_flip_rsum b (fun u => max (u - (3 + l)) 0)]
    congr 1; ext ζ; congr 1; ring

lemma pos_le_exp (t lam : ℝ) (hl : 0 < lam) : max t 0 ≤ exp (lam * t - 1) / lam := by
  rw [le_div_iff₀ hl]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  · rw [max_eq_left h]
    have := add_one_le_exp (lam * t - 1)
    linarith

/-- exponential-Markov bound (replaces Hoeffding) -/
lemma gY_le (b : Fin m → ℝ) {c : ℝ} (hc : 0 < c) (hs : 0 < ∑ j, b j ^ 2) :
    gY b c ≤ (∑ j, b j ^ 2) / c * exp (-c ^ 2 / (2 * ∑ j, b j ^ 2)) := by
  set s := ∑ j, b j ^ 2 with hsdef
  set lam := c / s with hlam
  have hl : 0 < lam := div_pos hc hs
  have h1 : gY b c ≤ Esign (fun ζ => exp (lam * rsum b ζ) * (exp (-lam * c - 1) / lam)) := by
    apply Esign_mono
    intro ζ
    refine (pos_le_exp _ lam hl).trans (le_of_eq ?_)
    rw [mul_div_assoc', ← exp_add]; ring_nf
  rw [Esign_mul_const, Esign_exp] at h1
  have h2 : ∏ j, cosh (lam * b j) ≤ exp (lam ^ 2 * s / 2) := by
    calc ∏ j, cosh (lam * b j) ≤ ∏ j, exp ((lam * b j) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun j _ => (cosh_pos _).le) (fun j _ => cosh_le_exp_half_sq _)
      _ = exp (lam ^ 2 * s / 2) := by
          rw [← exp_sum]; congr 1; rw [hsdef, mul_sum, sum_div]
          refine sum_congr rfl fun j _ => by ring
  have h3 : 0 ≤ exp (-lam * c - 1) / lam := by positivity
  calc gY b c ≤ exp (lam ^ 2 * s / 2) * (exp (-lam * c - 1) / lam) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    _ = s / c * exp (-c ^ 2 / (2 * s) - 1) := by
        rw [hlam, mul_div_assoc', ← exp_add]
        field_simp
        congr 1; field_simp; ring
    _ ≤ s / c * exp (-c ^ 2 / (2 * s)) := by
        gcongr; linarith

/-- the four-pattern sum: `P(ℓ) = g(3-ℓ) + g(3+ℓ)` bounds -/
lemma P_small (b : Fin m → ℝ) {l L0 : ℝ} (hL : |l| ≤ L0) :
    gY b (3 - l) + gY b (3 + l) ≤ gY b (3 - L0) + gY b 3 := by
  rw [abs_le] at hL
  rcases le_total 0 l with h | h
  · have := gY_anti b (show 3 - L0 ≤ 3 - l by linarith)
    have := gY_anti b (show (3:ℝ) ≤ 3 + l by linarith)
    linarith
  · have := gY_anti b (show 3 - L0 ≤ 3 + l by linarith)
    have := gY_anti b (show (3:ℝ) ≤ 3 - l by linarith)
    linarith

lemma P_big (b : Fin m → ℝ) {l A r : ℝ} (hA : |l| = A) (hAr : 3 + r ≤ A) :
    gY b (3 - l) + gY b (3 + l) ≤ (A - 3) + gY b r + gY b 3 := by
  rcases abs_cases l with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h] at hA; subst hA
    rw [gY_refl b (3 - l)]
    have := gY_anti b (show r ≤ -(3 - l) by linarith)
    have := gY_anti b (show (3:ℝ) ≤ 3 + l by linarith)
    linarith
  · rw [h] at hA
    rw [gY_refl b (3 + l)]
    have := gY_anti b (show r ≤ -(3 + l) by linarith)
    have := gY_anti b (show (3:ℝ) ≤ 3 - l by linarith)
    linarith

lemma exp_neg_five_halves : exp (-(5 / 2) : ℝ) ≤ 1 / 12 := by
  have h : (12 : ℝ) ≤ exp (5 / 2) := by
    have := sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this; linarith
  rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) h

lemma exp_neg_23 : exp (-(234 / 10) : ℝ) ≤ 1 / 250 := by
  have h : (250 : ℝ) ≤ exp (234 / 10) := by
    have := quadratic_le_exp_of_nonneg (x := (234 / 10 : ℝ)) (by norm_num); norm_num at this; linarith
  rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) h

/-- the core estimate of the near-extremal regime -/
theorem L_core (x : Fin 4 → ℝ) (b : Fin m → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1)
    (hsum : ∑ k, x k ^ 2 + ∑ j, b j ^ 2 = 4) (hT : 23 / 6 ≤ ∑ k, x k ^ 2)
    (hpos : 0 < ∑ j, b j ^ 2) :
    Esign (fun η => Esign (fun ζ => hinge (rsum x η + rsum b ζ))) < 1 / 8 := by
  set s := ∑ j, b j ^ 2 with hsdef
  have hs6 : s ≤ 1 / 6 := by linarith
  set r := Real.sqrt (1 - s) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by nlinarith
  have hr9 : (9128 : ℝ) / 10000 ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le; linarith
  simp only [Fin.sum_univ_four] at hsum hT
  have x0 := hx0 0; have x1 := hx0 1; have x2 := hx0 2; have x3 := hx0 3
  have y0 := hx1 0; have y1 := hx1 1; have y2 := hx1 2; have y3 := hx1 3
  -- each big coordinate is at least r
  have sq : ∀ k, x k ^ 2 ≤ 1 := fun k => by nlinarith [hx0 k, hx1 k]
  have sq0 := sq 0; have sq1 := sq 1; have sq2 := sq 2; have sq3 := sq 3
  have hk : ∀ k, 1 - s ≤ x k ^ 2 := by
    intro k
    fin_cases k
    · show 1 - s ≤ x 0 ^ 2; linarith
    · show 1 - s ≤ x 1 ^ 2; linarith
    · show 1 - s ≤ x 2 ^ 2; linarith
    · show 1 - s ≤ x 3 ^ 2; linarith
  have hge : ∀ k, r ≤ x k := by
    intro k
    rw [hr, ← Real.sqrt_sq (hx0 k)]
    exact Real.sqrt_le_sqrt (hk k)
  have z0 := hge 0; have z1 := hge 1; have z2 := hge 2; have z3 := hge 3
  set A := x 0 + x 1 + x 2 + x 3 with hAdef
  -- bounds on A
  have hAup : A ≤ 4 - s / 2 := by
    have hid : 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - A ^ 2 =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2 +
        (x 1 - x 3) ^ 2 + (x 2 - x 3) ^ 2 := by rw [hAdef]; ring
    have hsq : A ^ 2 ≤ (4 - s / 2) ^ 2 := by
      have := sq_nonneg (x 0 - x 1); have := sq_nonneg (x 0 - x 2)
      have := sq_nonneg (x 0 - x 3); have := sq_nonneg (x 1 - x 2)
      have := sq_nonneg (x 1 - x 3); have := sq_nonneg (x 2 - x 3)
      have := sq_nonneg (s / 2)
      have e : (4 - s / 2) ^ 2 = 16 - 4 * s + (s / 2) ^ 2 := by ring
      rw [e]; linarith
    exact abs_le_of_sq_le_sq' hsq (by linarith) |>.2
  have hAlo : 3 + r ≤ A := by
    have c : ∀ k, r + (x k ^ 2 - r ^ 2) / (1 + r) ≤ x k := by
      intro k
      have : (x k ^ 2 - r ^ 2) / (1 + r) ≤ x k - r := by
        rw [div_le_iff₀ (by positivity)]
        have h0 := mul_nonneg (sub_nonneg.2 (hge k)) (sub_nonneg.2 (hx1 k))
        have e : x k ^ 2 - r ^ 2 = (x k - r) * (1 + r) - (x k - r) * (1 - x k) := by ring
        rw [e]; linarith
      linarith
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
    have : 4 * r + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 4 * r ^ 2) / (1 + r) ≤ A := by
      have : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 4 * r ^ 2) / (1 + r) =
          (x 0 ^ 2 - r ^ 2) / (1 + r) + (x 1 ^ 2 - r ^ 2) / (1 + r) +
          (x 2 ^ 2 - r ^ 2) / (1 + r) + (x 3 ^ 2 - r ^ 2) / (1 + r) := by ring
      rw [this]; linarith
    have e : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 4 * r ^ 2) / (1 + r) = 3 * (1 - r) := by
      rw [div_eq_iff (by positivity)]
      have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 4 - s := by linarith
      rw [this]
      calc 4 - s - 4 * r ^ 2 = 3 * (1 - r ^ 2) := by rw [hrr]; ring
        _ = 3 * (1 - r) * (1 + r) := by ring
    linarith
  -- expand over the 16 sign patterns
  rw [Esign_four]
  simp only [Esign_hinge_shift]
  simp only [Fintype.sum_bool, rsum_four, sgn_true, sgn_false]
  have G := gY_nonneg b
  have t1 := P_big b (l := 1 * x 0 + 1 * x 1 + 1 * x 2 + 1 * x 3)
    (by rw [abs_of_nonneg (by linarith)]; ring) hAlo
  have t16 := P_big b (l := -1 * x 0 + -1 * x 1 + -1 * x 2 + -1 * x 3)
    (by rw [abs_of_nonpos (by linarith)]; ring) hAlo
  have t2 := P_small b (l := 1 * x 0 + 1 * x 1 + 1 * x 2 + -1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t3 := P_small b (l := 1 * x 0 + 1 * x 1 + -1 * x 2 + 1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t5 := P_small b (l := 1 * x 0 + -1 * x 1 + 1 * x 2 + 1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t9 := P_small b (l := -1 * x 0 + 1 * x 1 + 1 * x 2 + 1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t15 := P_small b (l := -1 * x 0 + -1 * x 1 + -1 * x 2 + 1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t14 := P_small b (l := -1 * x 0 + -1 * x 1 + 1 * x 2 + -1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t12 := P_small b (l := -1 * x 0 + 1 * x 1 + -1 * x 2 + -1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t8 := P_small b (l := 1 * x 0 + -1 * x 1 + -1 * x 2 + -1 * x 3) (L0 := 3 - r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t4 := P_small b (l := 1 * x 0 + 1 * x 1 + -1 * x 2 + -1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t6 := P_small b (l := 1 * x 0 + -1 * x 1 + 1 * x 2 + -1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t7 := P_small b (l := 1 * x 0 + -1 * x 1 + -1 * x 2 + 1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t10 := P_small b (l := -1 * x 0 + 1 * x 1 + 1 * x 2 + -1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t11 := P_small b (l := -1 * x 0 + 1 * x 1 + -1 * x 2 + 1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have t13 := P_small b (l := -1 * x 0 + -1 * x 1 + 1 * x 2 + 1 * x 3) (L0 := 2 - 2 * r)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have hr3 : gY b (3 - (3 - r)) = gY b r := by congr 1; ring
  rw [hr3] at t2 t3 t5 t9 t15 t14 t12 t8
  -- tail bounds
  have gr := gY_le b (c := r) (by linarith) hpos
  have g12 := gY_le b (c := 3 - (2 - 2 * r)) (by linarith) hpos
  have g3 := gY_le b (c := 3) (by norm_num) hpos
  rw [← hsdef] at gr g12 g3
  -- exponential bounds
  have e1 : exp (-r ^ 2 / (2 * s)) ≤ 1 / 12 := by
    have : -r ^ 2 / (2 * s) ≤ -(5 / 2) := by
      rw [hrr, div_le_iff₀ (by positivity)]; linarith
    exact (exp_le_exp.2 this).trans exp_neg_five_halves
  have hq : (28 : ℝ) / 10 ≤ 3 - (2 - 2 * r) := by linarith
  have hq2 : ((28 : ℝ) / 10) ^ 2 ≤ (3 - (2 - 2 * r)) ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
  have e2 : exp (-(3 - (2 - 2 * r)) ^ 2 / (2 * s)) ≤ 1 / 250 := by
    have : -(3 - (2 - 2 * r)) ^ 2 / (2 * s) ≤ -(234 / 10) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (exp_le_exp.2 this).trans exp_neg_23
  have e3 : exp (-(3:ℝ) ^ 2 / (2 * s)) ≤ 1 / 250 := by
    have : -(3:ℝ) ^ 2 / (2 * s) ≤ -(234 / 10) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (exp_le_exp.2 this).trans exp_neg_23
  have hsr : s / r ≤ s / (9128 / 10000) := div_le_div_of_nonneg_left hpos.le (by norm_num) hr9
  have hsq : s / (3 - (2 - 2 * r)) ≤ s / 1 := div_le_div_of_nonneg_left hpos.le (by norm_num) (by linarith)
  have gr' : gY b r ≤ s / (9128 / 10000) * (1 / 12) :=
    gr.trans (mul_le_mul hsr e1 (exp_pos _).le (by positivity))
  have g12' : gY b (3 - (2 - 2 * r)) ≤ s / 1 * (1 / 250) :=
    g12.trans (mul_le_mul hsq e2 (exp_pos _).le (by positivity))
  have g3' : gY b 3 ≤ s / 3 * (1 / 250) :=
    g3.trans (mul_le_mul_of_nonneg_left e3 (by positivity))
  have hfin : (2 * (A - 3) + 10 * gY b r + 6 * gY b (3 - (2 - 2 * r)) + 16 * gY b 3) / 16 < 1 / 8 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  refine lt_of_le_of_lt ?_ hfin
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]

/-- the value at the extremal configuration -/
lemma extremal_value (x : Fin 4 → ℝ) (hx : ∀ k, x k = 1) (b : Fin m → ℝ) (hb : ∀ j, b j = 0) :
    Esign (fun η => Esign (fun ζ => hinge (rsum x η + rsum b ζ))) = 1 / 8 := by
  have h0 : ∀ ζ, rsum b ζ = 0 := fun ζ => by simp [rsum, hb]
  simp only [h0, add_zero, Esign_const]
  rw [Esign_four]
  simp only [Fintype.sum_bool, rsum_four, sgn_true, sgn_false, hx]
  norm_num [hinge]

/-- moving a 4-set of coordinates to the front -/
lemma split_T {n : ℕ} (a : Fin n → ℝ) (T : Finset (Fin n)) (hT : T.card = 4) :
    ∃ m, ∃ x : Fin 4 → ℝ, ∃ b : Fin m → ℝ,
      (∀ F : ℝ → ℝ, Esign (fun ε => F (rsum a ε)) =
        Esign (fun η => Esign (fun ζ => F (rsum x η + rsum b ζ)))) ∧
      (∀ k, ∃ i ∈ T, x k = a i) ∧ (∀ j, ∃ i ∉ T, b j = a i) ∧
      ∑ k, x k ^ 2 = ∑ i ∈ T, a i ^ 2 ∧ ∑ k, x k ^ 2 + ∑ j, b j ^ 2 = ∑ i, a i ^ 2 := by
  have hn : 4 ≤ n := by
    have := Finset.card_le_univ T; rw [hT, Fintype.card_fin] at this; exact this
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + m := ⟨n - 4, by omega⟩
  have c1 : Fintype.card {i // i ∈ T} = 4 := by simp [hT]
  have c2 : Fintype.card {i // ¬ i ∈ T} = m := by
    rw [Fintype.card_subtype_compl, c1]; simp
  let e1 : Fin 4 ≃ {i // i ∈ T} := (Fintype.equivFinOfCardEq c1).symm
  let e2 : Fin m ≃ {i // ¬ i ∈ T} := (Fintype.equivFinOfCardEq c2).symm
  let σ : Equiv.Perm (Fin (4 + m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨m, fun k => a (e1 k), fun j => a (e2 j), ?_, ?_, ?_, ?_, ?_⟩
  · have hσ : (fun i => a (σ i)) = Fin.append (fun k => a (e1 k)) (fun j => a (e2 j)) := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · simp [σ, Fin.append_left]
      · simp [σ, Fin.append_right]
    intro F
    rw [← Esign_perm a σ F, hσ, Esign_append]
  · intro k; exact ⟨e1 k, (e1 k).2, rfl⟩
  · intro j; exact ⟨e2 j, (e2 j).2, rfl⟩
  · rw [Equiv.sum_comp e1 (fun i => a i ^ 2)]
    exact Finset.sum_coe_sort T (fun i => a i ^ 2)
  · have h := Equiv.sum_comp σ (fun i => a i ^ 2)
    rw [Fin.sum_univ_add] at h
    rw [← h]
    simp [σ]

/-- **Theorem L** (near-extremal regime) -/
theorem regimeL {n : ℕ} (a : Fin n → ℝ) (h1 : ∀ i, |a i| ≤ 1) (hs : ∑ i, a i ^ 2 = 4)
    (T : Finset (Fin n)) (hT : T.card = 4) (hTs : 23 / 6 ≤ ∑ i ∈ T, a i ^ 2) :
    Esign (fun ε => hinge (rsum a ε)) ≤ 1 / 8 ∧
      (Esign (fun ε => hinge (rsum a ε)) = 1 / 8 → (∀ i ∈ T, |a i| = 1) ∧ ∀ i ∉ T, a i = 0) := by
  rw [← Esign_abs a hinge]
  obtain ⟨m, x, b, hE, hx, hb, hxs, hxb⟩ := split_T (fun i => |a i|) T hT
  simp only [sq_abs] at hxs hxb
  rw [hE]
  have hx0 : ∀ k, 0 ≤ x k := fun k => by obtain ⟨i, -, h⟩ := hx k; rw [h]; exact abs_nonneg _
  have hx1 : ∀ k, x k ≤ 1 := fun k => by obtain ⟨i, -, h⟩ := hx k; rw [h]; exact h1 i
  rcases (sum_nonneg (fun j _ => sq_nonneg (b j)) : 0 ≤ ∑ j, b j ^ 2).lt_or_eq with hpos | hzero
  · have := L_core x b hx0 hx1 (by rw [hxb, hs]) (by rw [hxs]; exact hTs) hpos
    exact ⟨this.le, fun h => absurd h this.ne⟩
  · -- the extremal configuration
    have hTa : ∑ i ∈ T, a i ^ 2 = 4 := by linarith
    have hcomp : ∑ i ∈ Tᶜ, a i ^ 2 = 0 := by
      have := Finset.sum_add_sum_compl T (fun i => a i ^ 2); linarith
    have hoff : ∀ i ∉ T, a i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).1 hcomp i
        (Finset.mem_compl.2 hi)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hon : ∀ i ∈ T, |a i| = 1 := by
      have h0 : ∑ i ∈ T, (1 - a i ^ 2) = 0 := by
        rw [sum_sub_distrib, hTa]; simp [hT]
      have hnn : ∀ i ∈ T, 0 ≤ 1 - a i ^ 2 := fun i _ => by
        have := h1 i; nlinarith [abs_nonneg (a i), sq_abs (a i)]
      intro i hi
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i hi
      have : |a i| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (a i)]
    have hval := extremal_value x (fun k => by
        obtain ⟨i, hi, h⟩ := hx k; rw [h]; exact hon i hi) b
      (fun j => by obtain ⟨i, hi, h⟩ := hb j; rw [h, hoff i hi]; simp)
    exact ⟨hval.le, fun _ => ⟨hon, hoff⟩⟩

/-- the extremal configurations attain `1/8` -/
theorem extremal_eq {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.card = 4)
    (hon : ∀ i ∈ S, |a i| = 1) (hoff : ∀ i ∉ S, a i = 0) :
    Esign (fun ε => hinge (rsum a ε)) = 1 / 8 := by
  rw [← Esign_abs a hinge]
  obtain ⟨m, x, b, hE, hx, hb, -, -⟩ := split_T (fun i => |a i|) S hS
  rw [hE]
  exact extremal_value x (fun k => by obtain ⟨i, hi, h⟩ := hx k; rw [h]; exact hon i hi) b
    (fun j => by obtain ⟨i, hi, h⟩ := hb j; rw [h, hoff i hi]; simp)

end Hamming
