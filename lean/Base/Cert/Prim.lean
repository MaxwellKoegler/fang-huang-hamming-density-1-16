import Mathlib
import Base.Cert.Compute

/-!
# Soundness of the rational primitives of the checker

Rounding, interval arithmetic, Taylor enclosures of `cos`/`sin` (via `Complex.exp_bound'`), the
`cos` table, `cos` over an interval, rational square roots, powers and `exp(-t)`.
-/

open Real

namespace HCert

/-! ### rounding -/

lemma DEN_pos : (0 : ℚ) < DEN := by norm_num [DEN]

lemma rdn_le (q : ℚ) : rdn q ≤ q := by
  unfold rdn
  rw [div_le_iff₀ DEN_pos]
  exact Int.floor_le (q * DEN)

lemma le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup; have := rdn_le (-q); linarith

lemma rdn_nonneg {q : ℚ} (h : 0 ≤ q) : 0 ≤ rdn q := by
  unfold rdn
  apply div_nonneg _ DEN_pos.le
  exact_mod_cast Int.floor_nonneg.2 (mul_nonneg h DEN_pos.le)

lemma rup_nonneg {q : ℚ} (h : 0 ≤ q) : 0 ≤ rup q := h.trans (le_rup q)

lemma rdn_le' {x : ℝ} {q : ℚ} (h : (q : ℝ) ≤ x) : ((rdn q : ℚ) : ℝ) ≤ x :=
  le_trans (by exact_mod_cast rdn_le q) h

lemma le_rup' {x : ℝ} {q : ℚ} (h : x ≤ (q : ℝ)) : x ≤ ((rup q : ℚ) : ℝ) :=
  le_trans h (by exact_mod_cast le_rup q)

/-! ### intervals -/

/-- real membership in a rational interval -/
def mem (x : ℝ) (I : Iv) : Prop := ((I.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((I.hi : ℚ) : ℝ)

lemma qa_eq (x : ℚ) : qa x = |x| := by
  unfold qa; split_ifs with h
  · rw [abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.1 h)]

lemma mem_add {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x + y) (I.add J) := by
  unfold mem Iv.add at *
  constructor
  · apply rdn_le'; push_cast; linarith [hx.1, hy.1]
  · apply le_rup'; push_cast; linarith [hx.2, hy.2]

lemma mem_sub {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x - y) (I.sub J) := by
  unfold mem Iv.sub at *
  constructor
  · apply rdn_le'; push_cast; linarith [hx.1, hy.2]
  · apply le_rup'; push_cast; linarith [hx.2, hy.1]

lemma lin_bounds {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hy),
      (mul_le_mul_of_nonneg_right h2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hy),
      (mul_le_mul_of_nonpos_right h1 hy).trans (le_max_left _ _)⟩

lemma mul_bounds {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨l1, u1⟩ := lin_bounds (y := y) hx1 hx2
  have ha := lin_bounds (y := a) hy1 hy2
  have hb := lin_bounds (y := b) hy1 hy2
  simp only [mul_comm _ a, mul_comm _ b] at ha hb
  constructor
  · refine le_trans ?_ l1
    rcases min_choice (a * y) (b * y) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans ha.1
    · exact (min_le_right _ _).trans hb.1
  · refine u1.trans ?_
    rcases max_choice (a * y) (b * y) with h | h <;> rw [h]
    · exact ha.2.trans (le_max_left _ _)
    · exact hb.2.trans (le_max_right _ _)

lemma mem_mul {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x * y) (I.mul J) := by
  unfold mem Iv.mul at *
  have := mul_bounds hx.1 hx.2 hy.1 hy.2
  constructor
  · apply rdn_le'; push_cast; exact this.1
  · apply le_rup'; push_cast; exact this.2

/-! ### Taylor enclosures -/

def cRe (j : ℕ) (x : ℚ) : ℚ :=
  if j % 4 = 0 then x ^ j / j.factorial else if j % 4 = 2 then -(x ^ j / j.factorial) else 0
def sIm (j : ℕ) (x : ℚ) : ℚ :=
  if j % 4 = 1 then x ^ j / j.factorial else if j % 4 = 3 then -(x ^ j / j.factorial) else 0

lemma tc_eq (n : ℕ) (x : ℚ) :
    tc n x = (∑ j ∈ Finset.range n, cRe j x, ∑ j ∈ Finset.range n, sIm j x,
      x ^ n / n.factorial) := by
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    simp only [tc, ih, Finset.sum_range_succ, cRe, sIm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      split_ifs <;> first | ring | omega
    · simp only
      split_ifs <;> first | ring | omega
    · simp only [Nat.factorial_succ]; push_cast; field_simp; ring

lemma I_pow_mod (j : ℕ) : Complex.I ^ j = Complex.I ^ (j % 4) := by
  conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul]
  have : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [this, one_pow, one_mul]

lemma term_re_im (x : ℚ) (j : ℕ) :
    (((x : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) =
      (((cRe j x : ℚ) : ℝ) : ℂ) + (((sIm j x : ℚ) : ℝ) : ℂ) * Complex.I := by
  rw [mul_pow, I_pow_mod]
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold cRe sIm
  interval_cases h : j % 4 <;> simp [h] <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma taylor_bound (x : ℚ) (n : ℕ) (hx : 2 * |x| ≤ (n : ℚ) + 1) :
    |Real.cos x - ((∑ j ∈ Finset.range n, cRe j x : ℚ) : ℝ)| ≤ 2 * |((x ^ n / n.factorial : ℚ) : ℝ)| ∧
    |Real.sin x - ((∑ j ∈ Finset.range n, sIm j x : ℚ) : ℝ)| ≤ 2 * |((x ^ n / n.factorial : ℚ) : ℝ)| := by
  set z : ℂ := ((x : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ = |(x : ℝ)| := by simp [z]
  have hb := Complex.exp_bound' (x := z) (n := n) (by
    rw [hz, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * |(x : ℝ)| ≤ (n : ℝ) + 1 := by exact_mod_cast hx
    push_cast; linarith)
  have hsum : ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ) =
      (((∑ j ∈ Finset.range n, cRe j x : ℚ) : ℝ) : ℂ) +
        (((∑ j ∈ Finset.range n, sIm j x : ℚ) : ℝ) : ℂ) * Complex.I := by
    simp only [z, term_re_im, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; ring
  rw [hsum, hz] at hb
  have hR : ‖z‖ ^ n / (n.factorial : ℝ) * 2 = 2 * |((x ^ n / n.factorial : ℚ) : ℝ)| := by
    rw [hz]; push_cast; rw [abs_div, abs_pow]; simp; ring
  rw [hz] at hR
  rw [hR] at hb
  have he : Complex.exp z = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    simp only [z]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he] at hb
  set C : ℝ := ((∑ j ∈ Finset.range n, cRe j x : ℚ) : ℝ)
  set S : ℝ := ((∑ j ∈ Finset.range n, sIm j x : ℚ) : ℝ)
  set w : ℂ := (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I - ((C : ℂ) + (S : ℂ) * Complex.I)
  have hre : w.re = Real.cos x - C := by
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have him : w.im = Real.sin x - S := by
    simp only [w, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  constructor
  · rw [← hre]; exact (Complex.abs_re_le_norm w).trans hb
  · rw [← him]; exact (Complex.abs_im_le_norm w).trans hb

lemma cosPt_sound (x : ℚ) : mem (Real.cos x) (cosPt x).1 ∧ mem (Real.sin x) (cosPt x).2 := by
  unfold cosPt
  rw [tc_eq]
  split_ifs with h
  · rw [qa_eq] at h
    obtain ⟨h1, h2⟩ := taylor_bound x NT h
    rw [abs_le] at h1 h2
    push_cast at h1 h2
    simp only [mem, qa_eq]
    refine ⟨⟨rdn_le' ?_, le_rup' ?_⟩, ⟨rdn_le' ?_, le_rup' ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨⟨by simp [neg_one_le_cos], by simp [cos_le_one]⟩, ⟨by simp [neg_one_le_sin],
      by simp [sin_le_one]⟩⟩

lemma cosAt_eq (j : ℕ) : cosAt j = cosPt ((j : ℚ) / (GR : ℚ)) := by
  unfold cosAt
  split_ifs with h
  · simp only [tab, Array.getElem_ofFn]
  · rfl

/-! ### `cos` over an interval -/

lemma cosRange_sound (x1 x2 : ℚ) (x : ℝ) (h1 : (x1 : ℝ) ≤ x) (h2 : x ≤ x2) :
    mem (Real.cos x) (cosRange x1 x2) := by
  unfold cosRange
  simp only
  set j := ((x1 + x2) / 2 * (GR : ℚ) + 1 / 2).floor.toNat
  set m : ℚ := (j : ℚ) / (GR : ℚ)
  have hcs := cosAt_eq j
  obtain ⟨hc, hs⟩ := cosPt_sound m
  rw [← hcs] at hc hs
  set D : ℝ := x - m
  have hx : x = m + D := by simp [D]
  have hD1 : ((x1 - m : ℚ) : ℝ) ≤ D := by push_cast; simp [D]; linarith
  have hD2 : D ≤ ((x2 - m : ℚ) : ℝ) := by push_cast; simp [D]; linarith
  set d := max (qa (x1 - m)) (qa (x2 - m))
  have hd : |D| ≤ d := by
    simp only [d, qa_eq]
    push_cast
    rw [abs_le]
    constructor
    · have : -|((x1 : ℝ) - m)| ≤ (x1 : ℝ) - m := neg_abs_le _
      have := le_max_left |((x1 : ℝ) - m)| |((x2 : ℝ) - m)|
      push_cast at hD1; linarith
    · have : (x2 : ℝ) - m ≤ |((x2 : ℝ) - m)| := le_abs_self _
      have := le_max_right |((x1 : ℝ) - m)| |((x2 : ℝ) - m)|
      push_cast at hD2; linarith
  have hd0 : (0 : ℝ) ≤ d := (abs_nonneg D).trans hd
  have hDsq : D ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hcD : mem (Real.cos D) ⟨rdn (1 - d * d / 2), 1⟩ := by
    refine ⟨rdn_le' ?_, by simp [cos_le_one]⟩
    have := one_sub_sq_div_two_le_cos (x := D)
    push_cast; nlinarith
  have hsD : mem (Real.sin D) ⟨rdn ((x1 - m) - d * d * d / 6), rup ((x2 - m) + d * d * d / 6)⟩ := by
    have h := abs_sub_sin_le D
    have hD3 : |D| ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd 3
    rw [abs_le] at h
    refine ⟨rdn_le' ?_, le_rup' ?_⟩ <;> push_cast <;> push_cast at hD1 hD2 <;> nlinarith
  have := mem_sub (mem_mul hc hcD) (mem_mul hs hsD)
  rw [hx, cos_add]
  exact this

/-! ### absolute values -/

lemma supAbs_ok {y : ℝ} {I : Iv} (h : mem y I) (h1 : |y| ≤ 1) : |y| ≤ ((supAbs I : ℚ) : ℝ) := by
  unfold supAbs; simp only [qa_eq]; push_cast
  refine le_min h1 ?_
  rw [abs_le]; obtain ⟨a, b⟩ := h
  constructor
  · have : -|(I.lo : ℝ)| ≤ I.lo := neg_abs_le _
    have := le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|; linarith
  · have : (I.hi : ℝ) ≤ |(I.hi : ℝ)| := le_abs_self _
    have := le_max_right |(I.lo : ℝ)| |(I.hi : ℝ)|; linarith

lemma infAbs_ok {y : ℝ} {I : Iv} (h : mem y I) : ((infAbs I : ℚ) : ℝ) ≤ |y| := by
  unfold infAbs; obtain ⟨a, b⟩ := h
  split_ifs with h1 h2
  · have : (0 : ℝ) < I.lo := by exact_mod_cast h1
    rw [abs_of_pos (by linarith)]; exact a
  · have : (I.hi : ℝ) < 0 := by exact_mod_cast h2
    rw [abs_of_neg (by linarith)]; push_cast; linarith
  · simp

lemma infAbs_nonneg (I : Iv) : 0 ≤ infAbs I := by
  unfold infAbs; split_ifs with h1 h2
  · exact h1.le
  · linarith
  · exact le_rfl

/-! ### `π` and arguments -/

lemma PLO_lt : ((PLO : ℚ) : ℝ) < π := by
  have := pi_gt_d20; unfold PLO; push_cast; norm_num at this ⊢; linarith
lemma lt_PHI : π < ((PHI : ℚ) : ℝ) := by
  have := pi_lt_d20; unfold PHI; push_cast; norm_num at this ⊢; linarith
lemma PLO_pos : (0 : ℚ) < PLO := by norm_num [PLO]

lemma arg_range (k : ℕ) (a1 a2 : ℚ) (α : ℝ) (h0 : 0 ≤ a1) (h1 : (a1 : ℝ) ≤ α) (h2 : α ≤ a2) :
    ((xlo k a1 : ℚ) : ℝ) ≤ (k : ℝ) * (π / 3) * α ∧ (k : ℝ) * (π / 3) * α ≤ ((xhi k a2 : ℚ) : ℝ) := by
  have hp1 := PLO_lt.le
  have hp2 := lt_PHI.le
  have ha1 : (0 : ℝ) ≤ a1 := by exact_mod_cast h0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hPLO : (0 : ℝ) ≤ PLO := by exact_mod_cast PLO_pos.le
  constructor
  · apply rdn_le'; push_cast
    have : (k : ℝ) * PLO * a1 ≤ k * π * α :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 hk) h1 ha1 (by positivity)
    linarith
  · apply le_rup'; push_cast
    have : (k : ℝ) * π * α ≤ k * PHI * a2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp2 hk) h2 (by linarith)
        (mul_nonneg hk (by linarith [PLO_lt, pi_pos]))
    linarith

/-! ### square roots -/

lemma SQ_eq : (SQ : ℚ) = SQR * SQR := by norm_num [SQ, SQR]
lemma SQR_pos : (0 : ℚ) < SQR := by norm_num [SQR]

lemma sqrtLo_nonneg (q : ℚ) : 0 ≤ sqrtLo q := by
  unfold sqrtLo; split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) SQR_pos.le

lemma sqrtLo_le (q : ℚ) (x : ℝ) (hx : (q : ℝ) ≤ x) : ((sqrtLo q : ℚ) : ℝ) ≤ √x := by
  unfold sqrtLo
  split_ifs with h
  · simp
  push Not at h
  apply Real.le_sqrt_of_sq_le
  set y := (q * SQ).floor
  have hy0 : 0 ≤ y := Int.floor_nonneg.2 (mul_nonneg h.le (by norm_num [SQ]))
  have hs : ((y.toNat.sqrt : ℕ) : ℚ) ^ 2 ≤ q * SQ := by
    have h1 := Nat.sqrt_le' y.toNat
    have h2 : ((y.toNat : ℕ) : ℚ) = (y : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hy0
    have h3 : (y : ℚ) ≤ q * SQ := Int.floor_le _
    calc ((y.toNat.sqrt : ℕ) : ℚ) ^ 2 = ((y.toNat.sqrt ^ 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ (y.toNat : ℚ) := by exact_mod_cast h1
      _ ≤ q * SQ := by rw [h2]; exact h3
  have : ((y.toNat.sqrt : ℚ) / SQR) ^ 2 ≤ q := by
    rw [div_pow, div_le_iff₀ (pow_pos SQR_pos 2)]
    rw [SQ_eq] at hs; nlinarith
  have : (((y.toNat.sqrt : ℚ) / SQR : ℚ) : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast this
  push_cast at this ⊢; linarith

lemma le_sqrtHi (q : ℚ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (q : ℝ)) : √x ≤ ((sqrtHi q : ℚ) : ℝ) := by
  unfold sqrtHi
  split_ifs with h
  · have : (q : ℝ) ≤ 0 := by exact_mod_cast h
    have : x = 0 := by linarith
    simp [this]
  push Not at h
  set y := (q * SQ).floor + 1
  have hy0 : 0 ≤ y := by
    have h' : 0 ≤ (q * SQ).floor := Int.floor_nonneg.2 (mul_nonneg h.le (by norm_num [SQ] : (0:ℚ) ≤ SQ))
    simp only [y]; omega
  set s := y.toNat.sqrt
  have hlt : q * SQ < ((s + 1 : ℕ) : ℚ) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt' y.toNat
    have h2 : ((y.toNat : ℕ) : ℚ) = (y : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hy0
    have h3 : q * SQ < (y : ℚ) := by simp only [y]; push_cast; exact Int.lt_floor_add_one _
    calc q * SQ < (y : ℚ) := h3
      _ = (y.toNat : ℚ) := h2.symm
      _ < ((s.succ ^ 2 : ℕ) : ℚ) := by exact_mod_cast h1
      _ = ((s + 1 : ℕ) : ℚ) ^ 2 := by push_cast; ring
  push_cast at hlt
  have hq : q ≤ (((s : ℚ) + 1) / SQR) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos SQR_pos 2)]; rw [SQ_eq] at hlt; nlinarith
  have hpos : (0 : ℝ) ≤ ((((s : ℚ) + 1) / SQR : ℚ) : ℝ) := by
    have := SQR_pos; exact_mod_cast div_nonneg (by positivity) this.le
  rw [Real.sqrt_le_left hpos]
  have : (q : ℝ) ≤ ((((s : ℚ) + 1) / SQR : ℚ) : ℝ) ^ 2 := by exact_mod_cast hq
  push_cast at this ⊢
  linarith

/-! ### powers -/

lemma powUp_nonneg {x : ℚ} (hx : 0 ≤ x) : ∀ n, 0 ≤ powUp x n
  | 0 => by simp [powUp]
  | n + 1 => rup_nonneg (mul_nonneg (powUp_nonneg hx n) hx)

lemma pow_le_powUp {x : ℚ} {y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) : ∀ n, y ^ n ≤ ((powUp x n : ℚ) : ℝ)
  | 0 => by simp [powUp]
  | n + 1 => by
    simp only [powUp]
    apply le_rup'
    push_cast
    rw [pow_succ]
    exact mul_le_mul (pow_le_powUp hy h n) h hy (by exact_mod_cast powUp_nonneg (by exact_mod_cast hy.trans h) n)

lemma powDn_nonneg {x : ℚ} (hx : 0 ≤ x) : ∀ n, 0 ≤ powDn x n
  | 0 => by simp [powDn]
  | n + 1 => rdn_nonneg (mul_nonneg (powDn_nonneg hx n) hx)

lemma powDn_le {x : ℚ} {y : ℝ} (hx : 0 ≤ x) (h : (x : ℝ) ≤ y) : ∀ n, ((powDn x n : ℚ) : ℝ) ≤ y ^ n
  | 0 => by simp [powDn]
  | n + 1 => by
    simp only [powDn]
    apply rdn_le'
    push_cast
    rw [pow_succ]
    exact mul_le_mul (powDn_le hx h n) h (by exact_mod_cast hx) (pow_nonneg ((by exact_mod_cast hx : (0:ℝ) ≤ x).trans h) _)

/-! ### `exp(-t)` -/

lemma expSum_eq (n : ℕ) (x : ℚ) :
    expSum n x = (∑ j ∈ Finset.range n, x ^ j / j.factorial, x ^ n / n.factorial) := by
  induction n with
  | zero => simp [expSum]
  | succ n ih =>
    simp only [expSum, ih, Finset.sum_range_succ, Nat.factorial_succ]
    refine Prod.ext rfl ?_
    simp only; push_cast; field_simp; ring

lemma exp_neg_le_expNegUp (t : ℚ) (x : ℝ) (hx0 : 0 ≤ x) (h : (t : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((expNegUp t : ℚ) : ℝ) := by
  unfold expNegUp
  simp only
  have ht' : ((rdn t : ℚ) : ℝ) ≤ x := rdn_le' h
  split_ifs with h0
  · simp; exact hx0
  push Not at h0
  set t' := rdn t
  set S := (expSum 20 (t' / 64)).1
  have hS : (S : ℝ) ≤ Real.exp ((t' : ℝ) / 64) := by
    simp only [S, expSum_eq]
    push_cast
    have : (0:ℝ) < t' := by exact_mod_cast h0
    exact Real.sum_le_exp_of_nonneg (by positivity) 20
  have hS1 : (1 : ℚ) ≤ S := by
    simp only [S, expSum_eq]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ i ∈ Finset.range 19, (t' / 64) ^ (i + 1) / ((i + 1).factorial : ℚ) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  set y := rup (1 / S)
  have hy : Real.exp (-((t' : ℝ) / 64)) ≤ (y : ℝ) := by
    apply le_rup'
    rw [Real.exp_neg]
    push_cast
    rw [one_div]
    have : (1:ℝ) ≤ S := by exact_mod_cast hS1
    exact inv_anti₀ (by linarith) hS
  have sq_step : ∀ (u : ℝ) (z : ℚ), 0 ≤ u → u ≤ z → u ^ 2 ≤ ((rup (z * z) : ℚ) : ℝ) := by
    intro u z hu hz
    apply le_rup'; push_cast; nlinarith
  have e0 : 0 ≤ Real.exp (-((t' : ℝ) / 64)) := (Real.exp_pos _).le
  have hexp : Real.exp (-x) ≤ Real.exp (-((t' : ℝ) / 64)) ^ 64 := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.2; push_cast; linarith
  refine hexp.trans ?_
  have p1 := sq_step _ _ e0 hy
  have p2 := sq_step _ _ (by positivity) p1
  have p3 := sq_step _ _ (by positivity) p2
  have p4 := sq_step _ _ (by positivity) p3
  have p5 := sq_step _ _ (by positivity) p4
  have p6 := sq_step _ _ (by positivity) p5
  calc Real.exp (-((t' : ℝ) / 64)) ^ 64 =
      (((((Real.exp (-((t' : ℝ) / 64)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ _ := p6

end HCert
