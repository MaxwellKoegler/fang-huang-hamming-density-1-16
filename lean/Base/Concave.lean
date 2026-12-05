import Mathlib

/-!
# The concavity lemma and the cell bounds (Lemmas 6.1–6.3 of the paper)

* `T_mono`: `tan x / x` is nondecreasing on any interval of `(0,∞)` free of zeros of `cos`.
* `phi_concave`: `b ↦ log |cos (γ √b)|` is concave on `{b ∈ [A,B] : cos(γ√b) ≠ 0}` (`0 ≤ A`).
* abstract log-concavity consequences for `G ≥ 0` with `log G` concave on its support in `[A,B]`
  and no zeros in `(A,B)`: Jensen (`prod_le_mean_pow`) and the vertex bound (`vertex_bound`).
-/

open Real Set Finset

namespace Hamming

/-! ### `tan x / x` is monotone -/

lemma T_hasDeriv {x : ℝ} (hx : x ≠ 0) (hc : cos x ≠ 0) :
    HasDerivAt (fun x => sin x / (x * cos x)) ((x - sin x * cos x) / (x * cos x) ^ 2) x := by
  have h1 := hasDerivAt_sin x
  have h2 := (hasDerivAt_id x).mul (hasDerivAt_cos x)
  have h3 := h1.div h2 (mul_ne_zero hx hc)
  have hsc := sin_sq_add_cos_sq x
  convert h3 using 1
  show _ = (cos x * (x * cos x) - sin x * (1 * cos x + x * -sin x)) / (x * cos x) ^ 2
  congr 1
  linear_combination (-x) * hsc
  funext y; simp [Pi.div_apply]

lemma T_mono {x1 x2 : ℝ} (h0 : 0 < x1) (h12 : x1 ≤ x2) (hc : ∀ x ∈ Icc x1 x2, cos x ≠ 0) :
    sin x1 / (x1 * cos x1) ≤ sin x2 / (x2 * cos x2) := by
  have hd : ∀ x ∈ Icc x1 x2, HasDerivAt (fun x => sin x / (x * cos x))
      ((x - sin x * cos x) / (x * cos x) ^ 2) x :=
    fun x hx => T_hasDeriv (by linarith [hx.1]) (hc x hx)
  have mono : MonotoneOn (fun x => sin x / (x * cos x)) (Icc x1 x2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x1 x2)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hx0 : 0 ≤ 2 * x := by linarith [hx.1]
      have := sin_le hx0
      rw [sin_two_mul] at this
      linarith
  exact mono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

/-! ### abstract log-concave functions on an interval -/

/-- support of `G` inside `[A,B]` -/
def supp (G : ℝ → ℝ) (A B : ℝ) : Set ℝ := {t | t ∈ Icc A B ∧ G t ≠ 0}

lemma supp_convex {G : ℝ → ℝ} {A B : ℝ} (hint : ∀ t ∈ Ioo A B, G t ≠ 0) :
    Convex ℝ (supp G A B) := by
  apply Set.OrdConnected.convex
  constructor
  intro x hx y hy t ht
  refine ⟨⟨hx.1.1.trans ht.1, ht.2.trans hy.1.2⟩, ?_⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact hx.2
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h']; exact hy.2
  exact hint t ⟨lt_of_le_of_lt hx.1.1 h, lt_of_lt_of_le h' hy.1.2⟩

/-- hypotheses: `G ≥ 0`, no zeros in `(A,B)`, `log G` concave on the support -/
structure LogConc (G : ℝ → ℝ) (A B : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ G t
  hint : ∀ t ∈ Ioo A B, G t ≠ 0
  conc : ConcaveOn ℝ (supp G A B) (fun t => log (G t))

/-- Jensen: `Π G(b_i) ≤ G(mean)^N` -/
lemma prod_le_mean_pow {G : ℝ → ℝ} {A B : ℝ} (hG : LogConc G A B) {N : ℕ} (hN : 0 < N)
    (b : Fin N → ℝ) (hb : ∀ i, b i ∈ Icc A B) :
    ∏ i, G (b i) ≤ G ((∑ i, b i) / N) ^ N := by
  by_cases hz : ∃ i, G (b i) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact pow_nonneg (hG.nonneg _) _
  push Not at hz
  have hmem : ∀ i, b i ∈ supp G A B := fun i => ⟨hb i, hz i⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by simp; field_simp
  have hJ := hG.conc.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (N : ℝ)) (p := b)
    (fun _ _ => by positivity) hw (fun i _ => hmem i)
  simp only [smul_eq_mul] at hJ
  have hmean : ∑ i, 1 / (N : ℝ) * b i = (∑ i, b i) / N := by rw [← mul_sum]; ring
  rw [hmean] at hJ
  have hmeanmem : (∑ i, b i) / N ∈ supp G A B := by
    rw [← hmean]
    exact (supp_convex hG.hint).sum_mem (fun _ _ => by positivity) hw (fun i _ => hmem i)
  have hpos : ∀ i, 0 < G (b i) := fun i => lt_of_le_of_ne (hG.nonneg _) (hz i).symm
  have hmpos : 0 < G ((∑ i, b i) / N) := lt_of_le_of_ne (hG.nonneg _) hmeanmem.2.symm
  have hsum : ∑ i, log (G (b i)) ≤ N * log (G ((∑ i, b i) / N)) := by
    rw [← mul_sum] at hJ
    have := mul_le_mul_of_nonneg_left hJ hNr.le
    rw [← mul_assoc, mul_one_div_cancel hNr.ne', one_mul] at this
    exact this
  calc ∏ i, G (b i) = exp (∑ i, log (G (b i))) := by
        rw [exp_sum]; exact prod_congr rfl fun i _ => (exp_log (hpos i)).symm
    _ ≤ exp (N * log (G ((∑ i, b i) / N))) := exp_le_exp.2 hsum
    _ = G ((∑ i, b i) / N) ^ N := by rw [exp_natCast_mul, exp_log hmpos]

/-- the two-point exchange -/
lemma pair_exchange {G : ℝ → ℝ} {A B : ℝ} (hG : LogConc G A B) {x y : ℝ}
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
    ∃ u v, u + v = x + y ∧ v ∈ Icc A B ∧ (u = A ∨ u = B) ∧ G u * G v ≤ G x * G y := by
  set c := x + y with hc
  set lo := max A (c - B)
  set hi := min B (c - A)
  have hlo : lo ≤ x := max_le hx.1 (by linarith [hy.2])
  have hhi : x ≤ hi := le_min hx.2 (by linarith [hy.1])
  -- the two extreme configurations
  have ext : ∀ t, (t = lo ∨ t = hi) → ∃ u v, u + v = c ∧ v ∈ Icc A B ∧ (u = A ∨ u = B) ∧
      G u * G v = G t * G (c - t) := by
    intro t ht
    have htA : A ≤ t := by rcases ht with rfl | rfl <;> simp [lo, hi] <;> constructor <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
    have htB : t ≤ B := by rcases ht with rfl | rfl <;> simp [lo, hi] <;> (try constructor) <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
    have hct : c - t ∈ Icc A B := by
      have h1 : lo ≤ c - A := max_le (by linarith [hx.1, hy.1, hx.2, hy.2]) (by linarith [hx.1, hy.1, hx.2, hy.2])
      have h2 : c - B ≤ lo := le_max_right _ _
      have h3 : hi ≤ c - A := min_le_right _ _
      have h4 : c - B ≤ hi := le_min (by linarith [hx.1, hy.1, hx.2, hy.2]) (by linarith [hx.1, hy.1, hx.2, hy.2])
      rcases ht with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    rcases ht with rfl | rfl
    · rcases le_total A (c - B) with h | h
      · refine ⟨B, lo, by simp [lo, max_eq_right h], ⟨htA, htB⟩, Or.inr rfl, ?_⟩
        simp only [lo, max_eq_right h]; rw [show c - (c - B) = B by ring, mul_comm]
      · exact ⟨lo, c - lo, by ring, hct, Or.inl (by simp [lo, max_eq_left h]), rfl⟩
    · rcases le_total B (c - A) with h | h
      · exact ⟨hi, c - hi, by ring, hct, Or.inr (by simp [hi, min_eq_left h]), rfl⟩
      · refine ⟨A, hi, by simp [hi, min_eq_right h], ⟨htA, htB⟩, Or.inl rfl, ?_⟩
        simp only [hi, min_eq_right h]; rw [show c - (c - A) = A by ring, mul_comm]
  have hcx : c - x = y := by ring
  -- if an extreme configuration vanishes we are done
  by_cases h0 : G lo * G (c - lo) = 0 ∨ G hi * G (c - hi) = 0
  · rcases h0 with h0 | h0
    · obtain ⟨u, v, h1, h2, h3, h4⟩ := ext lo (Or.inl rfl)
      exact ⟨u, v, h1, h2, h3, by rw [h4, h0]; exact mul_nonneg (hG.nonneg _) (hG.nonneg _)⟩
    · obtain ⟨u, v, h1, h2, h3, h4⟩ := ext hi (Or.inr rfl)
      exact ⟨u, v, h1, h2, h3, by rw [h4, h0]; exact mul_nonneg (hG.nonneg _) (hG.nonneg _)⟩
  push Not at h0
  -- otherwise everything on `[lo, hi]` is in the support, and `log` of the product is concave
  have hA : A ≤ lo := le_max_left _ _
  have hB : hi ≤ B := min_le_left _ _
  have hA' : c - hi ≥ A := by have := min_le_right B (c - A); linarith
  have hB' : c - lo ≤ B := by have := le_max_right A (c - B); linarith
  have hsupp1 : ∀ t ∈ Icc lo hi, t ∈ supp G A B := by
    intro t ht
    refine ⟨⟨hA.trans ht.1, ht.2.trans hB⟩, ?_⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact left_ne_zero_of_mul h0.1
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h']; exact left_ne_zero_of_mul h0.2
    exact hG.hint t ⟨lt_of_le_of_lt hA h, lt_of_lt_of_le h' hB⟩
  have hsupp2 : ∀ t ∈ Icc lo hi, c - t ∈ supp G A B := by
    intro t ht
    refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact right_ne_zero_of_mul h0.2
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · rw [← h']; exact right_ne_zero_of_mul h0.1
    exact hG.hint _ ⟨by linarith, by linarith⟩
  have hconc : ConcaveOn ℝ (Icc lo hi) (fun t => log (G t) + log (G (c - t))) := by
    refine ⟨convex_Icc lo hi, ?_⟩
    intro s hs t ht a b ha hb hab
    have e1 := hG.conc.2 (hsupp1 s hs) (hsupp1 t ht) ha hb hab
    have e2 := hG.conc.2 (hsupp2 s hs) (hsupp2 t ht) ha hb hab
    simp only [smul_eq_mul] at e1 e2 ⊢
    have : a * (c - s) + b * (c - t) = c - (a * s + b * t) := by
      linear_combination c * hab
    rw [this] at e2
    linarith
  have hseg : x ∈ segment ℝ lo hi := by rw [segment_eq_Icc (hlo.trans hhi)]; exact ⟨hlo, hhi⟩
  have hmin := hconc.min_le_of_mem_segment ⟨le_rfl, hlo.trans hhi⟩ ⟨hlo.trans hhi, le_rfl⟩ hseg
  have hpos : ∀ t ∈ Icc lo hi, 0 < G t * G (c - t) := fun t ht =>
    mul_pos (lt_of_le_of_ne (hG.nonneg _) (hsupp1 t ht).2.symm)
      (lt_of_le_of_ne (hG.nonneg _) (hsupp2 t ht).2.symm)
  have hlog : ∀ t ∈ Icc lo hi, log (G t) + log (G (c - t)) = log (G t * G (c - t)) := fun t ht =>
    (log_mul (hsupp1 t ht).2 (hsupp2 t ht).2).symm
  rcases min_le_iff.1 hmin with h | h
  · obtain ⟨u, v, h1, h2, h3, h4⟩ := ext lo (Or.inl rfl)
    refine ⟨u, v, h1, h2, h3, ?_⟩
    rw [h4, ← hcx]
    rw [hlog _ ⟨le_rfl, hlo.trans hhi⟩, hlog _ ⟨hlo, hhi⟩] at h
    exact (log_le_log_iff (hpos _ ⟨le_rfl, hlo.trans hhi⟩) (hpos _ ⟨hlo, hhi⟩)).1 h
  · obtain ⟨u, v, h1, h2, h3, h4⟩ := ext hi (Or.inr rfl)
    refine ⟨u, v, h1, h2, h3, ?_⟩
    rw [h4, ← hcx]
    rw [hlog _ ⟨hlo.trans hhi, le_rfl⟩, hlog _ ⟨hlo, hhi⟩] at h
    exact (log_le_log_iff (hpos _ ⟨hlo.trans hhi, le_rfl⟩) (hpos _ ⟨hlo, hhi⟩)).1 h

/-- the vertex bound: the product is at least its value at some vertex of the polytope -/
lemma vertex_bound {G : ℝ → ℝ} {A B : ℝ} (hG : LogConc G A B) :
    ∀ (N : ℕ) (b : Fin (N + 1) → ℝ), (∀ i, b i ∈ Icc A B) →
      ∃ p q : ℕ, p + q = N ∧ ∃ f ∈ Icc A B, p * A + q * B + f = ∑ i, b i ∧
        G A ^ p * G B ^ q * G f ≤ ∏ i, G (b i) := by
  intro N
  induction N with
  | zero =>
    intro b hb
    exact ⟨0, 0, rfl, b 0, hb 0, by simp, by simp⟩
  | succ N ih =>
    intro b hb
    obtain ⟨p, q, hpq, f, hf, hsum, hprod⟩ := ih (fun i => b i.succ) (fun i => hb i.succ)
    obtain ⟨u, v, huv, hv, hu, hG2⟩ := pair_exchange hG (hb 0) hf
    have hprodb : ∏ i, G (b i) = G (b 0) * ∏ i : Fin (N + 1), G (b i.succ) := Fin.prod_univ_succ _
    have hsumb : ∑ i, b i = b 0 + ∑ i : Fin (N + 1), b i.succ := Fin.sum_univ_succ _
    have key : G A ^ p * G B ^ q * (G u * G v) ≤ ∏ i, G (b i) := by
      rw [hprodb]
      calc G A ^ p * G B ^ q * (G u * G v) ≤ G A ^ p * G B ^ q * (G (b 0) * G f) :=
            mul_le_mul_of_nonneg_left hG2 (mul_nonneg (pow_nonneg (hG.nonneg _) _)
              (pow_nonneg (hG.nonneg _) _))
        _ = G (b 0) * (G A ^ p * G B ^ q * G f) := by ring
        _ ≤ G (b 0) * ∏ i : Fin (N + 1), G (b i.succ) :=
            mul_le_mul_of_nonneg_left hprod (hG.nonneg _)
    rcases hu with rfl | rfl
    · refine ⟨p + 1, q, by omega, v, hv, ?_, ?_⟩
      · rw [hsumb, ← hsum]; push_cast; linarith
      · rw [pow_succ]; refine le_trans (le_of_eq ?_) key; ring
    · refine ⟨p, q + 1, by omega, v, hv, ?_, ?_⟩
      · rw [hsumb, ← hsum]; push_cast; linarith
      · rw [pow_succ]; refine le_trans (le_of_eq ?_) key; ring

/-! ### the cosine instance -/

lemma phi_hasDeriv {γ b : ℝ} (hb : 0 < b) (hc : cos (γ * √b) ≠ 0) :
    HasDerivAt (fun b => log |cos (γ * √b)|)
      (-(γ * (1 / (2 * √b))) * (sin (γ * √b) / cos (γ * √b))) b := by
  have hs := (Real.hasDerivAt_sqrt hb.ne').const_mul γ
  have hl := hs.cos.log hc
  have e : (fun b => log |cos (γ * √b)|) = fun b => log (cos (γ * √b)) := by
    funext y; rw [log_abs]
  rw [e]
  convert hl using 1
  ring

lemma logconc_cos {γ A B : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hint : ∀ b ∈ Ioo A B, cos (γ * √b) ≠ 0) : LogConc (fun b => |cos (γ * √b)|) A B := by
  refine ⟨fun t => abs_nonneg _, fun t ht => abs_ne_zero.2 (hint t ht), ?_⟩
  set D := supp (fun b => |cos (γ * √b)|) A B with hD
  have hDc : Convex ℝ D := supp_convex (fun t ht => abs_ne_zero.2 (hint t ht))
  have hDne : ∀ b ∈ D, cos (γ * √b) ≠ 0 := fun b hb => abs_ne_zero.1 hb.2
  have hint' : interior D ⊆ Ioo A B := by
    rw [← interior_Icc]; exact interior_mono (fun t ht => ht.1)
  have hder : ∀ b ∈ interior D, HasDerivAt (fun b => log |cos (γ * √b)|)
      (-(γ * (1 / (2 * √b))) * (sin (γ * √b) / cos (γ * √b))) b := fun b hb =>
    phi_hasDeriv (lt_of_le_of_lt hA (hint' hb).1) (hDne b (interior_subset hb))
  apply AntitoneOn.concaveOn_of_deriv hDc
  · intro b hb
    have hc := hDne b hb
    exact ((continuous_cos.comp (continuous_const.mul continuous_sqrt)).continuousAt.abs.log
      (abs_ne_zero.2 hc)).continuousWithinAt
  · exact fun b hb => (hder b hb).differentiableAt.differentiableWithinAt
  · intro b1 hb1 b2 hb2 h12
    rw [(hder b1 hb1).deriv, (hder b2 hb2).deriv]
    have hb1p : 0 < b1 := lt_of_le_of_lt hA (hint' hb1).1
    have hb2p : 0 < b2 := lt_of_le_of_lt hA (hint' hb2).1
    set x1 := γ * √b1
    set x2 := γ * √b2
    have hx1 : 0 < x1 := mul_pos hγ (Real.sqrt_pos.2 hb1p)
    have hx12 : x1 ≤ x2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h12) hγ.le
    have hcos : ∀ x ∈ Icc x1 x2, cos x ≠ 0 := by
      intro x hx
      have hxγ : 0 ≤ x / γ := div_nonneg (hx1.le.trans hx.1) hγ.le
      have hb : (x / γ) ^ 2 ∈ D := by
        apply hDc.segment_subset (interior_subset hb1) (interior_subset hb2)
        rw [segment_eq_Icc h12]
        constructor
        · have : √b1 ≤ x / γ := by rw [le_div_iff₀ hγ]; linarith [hx.1]
          calc b1 = √b1 ^ 2 := (sq_sqrt hb1p.le).symm
            _ ≤ (x / γ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
        · have : x / γ ≤ √b2 := by rw [div_le_iff₀ hγ]; linarith [hx.2]
          calc (x / γ) ^ 2 ≤ √b2 ^ 2 := pow_le_pow_left₀ hxγ this 2
            _ = b2 := sq_sqrt hb2p.le
      have := hDne _ hb
      rwa [Real.sqrt_sq hxγ, mul_div_cancel₀ _ hγ.ne'] at this
    have hT := T_mono hx1 hx12 hcos
    have e1 : -(γ * (1 / (2 * √b1))) * (sin x1 / cos x1) = -(γ ^ 2 / 2) * (sin x1 / (x1 * cos x1)) := by
      have : √b1 ≠ 0 := (Real.sqrt_pos.2 hb1p).ne'
      have := hcos x1 ⟨le_rfl, hx12⟩
      simp only [x1]; field_simp
    have e2 : -(γ * (1 / (2 * √b2))) * (sin x2 / cos x2) = -(γ ^ 2 / 2) * (sin x2 / (x2 * cos x2)) := by
      have : √b2 ≠ 0 := (Real.sqrt_pos.2 hb2p).ne'
      have := hcos x2 ⟨hx12, le_rfl⟩
      simp only [x2]; field_simp
    rw [e1, e2]
    have : 0 ≤ γ ^ 2 / 2 := by positivity
    nlinarith

/-- **Cell upper bound** (Jensen): `Π |cos(γ a_i)| ≤ |cos(γ √(m/N))|^N` -/
lemma cell_upper {γ A B : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hint : ∀ b ∈ Ioo A B, cos (γ * √b) ≠ 0) {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ^ 2 ∈ Icc A B) :
    ∏ i, |cos (γ * a i)| ≤ |cos (γ * √((∑ i, a i ^ 2) / N))| ^ N := by
  have h := prod_le_mean_pow (logconc_cos hγ hA hint) hN (fun i => a i ^ 2) ha
  simp only [Real.sqrt_sq (ha0 _)] at h
  exact h

/-- **Cell lower bound** (vertex argument) -/
lemma cell_lower {γ l r : ℝ} (hγ : 0 < γ) (hl : 0 ≤ l)
    (hint : ∀ b ∈ Ioo (l ^ 2) (r ^ 2), cos (γ * √b) ≠ 0) (N : ℕ) (a : Fin (N + 1) → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ^ 2 ∈ Icc (l ^ 2) (r ^ 2)) (hr : 0 ≤ r) :
    ∃ p q : ℕ, p + q = N ∧ ∃ f ∈ Icc (l ^ 2) (r ^ 2), p * l ^ 2 + q * r ^ 2 + f = ∑ i, a i ^ 2 ∧
      |cos (γ * l)| ^ p * |cos (γ * r)| ^ q * |cos (γ * √f)| ≤ ∏ i, |cos (γ * a i)| := by
  obtain ⟨p, q, hpq, f, hf, hs, hp⟩ :=
    vertex_bound (logconc_cos hγ (sq_nonneg l) hint) N (fun i => a i ^ 2) ha
  refine ⟨p, q, hpq, f, hf, hs, ?_⟩
  simp only [Real.sqrt_sq (ha0 _), Real.sqrt_sq hl, Real.sqrt_sq hr] at hp
  exact hp

end Hamming
