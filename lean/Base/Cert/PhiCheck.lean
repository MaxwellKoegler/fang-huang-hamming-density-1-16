import Base.Cert.Prim
import Base.Majorant
import Base.RegimeS

/-!
# Certified positivity of the majorants `Φ₅`, `Φ₆` on `[0,3]`

`Φ(u) = u² + c₀ + Σ_{k=1}^K c_k cos(kπu/3)`.  On a box `[u₁,u₂] ⊆ [0,3]` each cosine argument is
reduced by `2πj` (`j = ⌊k u₁/6⌋`) into the range of the cos table and enclosed by `cosRange`;
the box passes when the resulting rational lower bound is positive.  Bisection otherwise.
-/

open Real Set Finset

namespace HCert

/-- rational coefficients of `Φ₅` (same values as `Hamming.c5`) -/
def cq5 : Nat → Rat
  | 0 => -5823 / 2000
  | 1 => 1399 / 400
  | 2 => -1973 / 2500
  | 3 => 2969 / 10000
  | 4 => -153 / 1250
  | _ => 3 / 80

/-- lower bound of `c * y` for `y ∈ I` -/
def cLo (c : Rat) (I : Iv) : Rat := if 0 ≤ c then c * I.lo else c * I.hi

/-- enclosure of `cos (k π u / 3)` for `u ∈ [u1, u2]`, `0 ≤ u1` -/
def cosK (k : Nat) (u1 u2 : Rat) : Iv :=
  let j : Rat := ((k * u1 / 6).floor.toNat : Rat)
  cosRange (xlo 1 (k * u1 - 6 * j)) (xhi 1 (k * u2 - 6 * j))

def phiLoAux (c : Nat → Rat) (u1 u2 : Rat) : Nat → Rat
  | 0 => u1 * u1 + c 0
  | k + 1 => phiLoAux c u1 u2 k + cLo (c (k + 1)) (cosK (k + 1) u1 u2)

def phiOK (c : Nat → Rat) (K : Nat) : Nat → Rat → Rat → Bool
  | 0, u1, u2 => decide (0 < rdn (phiLoAux c u1 u2 K))
  | f + 1, u1, u2 =>
    if 0 < rdn (phiLoAux c u1 u2 K) then true
    else
      let m := (u1 + u2) / 2
      phiOK c K f u1 m && phiOK c K f m u2

/-! ### soundness -/

lemma cLo_le (c : ℚ) (I : Iv) (y : ℝ) (h : mem y I) : ((cLo c I : ℚ) : ℝ) ≤ (c : ℝ) * y := by
  obtain ⟨h1, h2⟩ := h
  unfold cLo
  split_ifs with hc
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hc)
  · push_cast
    have : (c : ℝ) ≤ 0 := by push Not at hc; exact_mod_cast hc.le
    exact mul_le_mul_of_nonpos_left h2 this

lemma cosK_sound (k : ℕ) (u1 u2 : ℚ) (u : ℝ) (h0 : 0 ≤ u1) (h1 : (u1 : ℝ) ≤ u) (h2 : u ≤ u2) :
    mem (cos ((k : ℝ) * (π / 3) * u)) (cosK k u1 u2) := by
  unfold cosK
  simp only
  set J : ℕ := ((k : ℚ) * u1 / 6).floor.toNat
  have hfl : (0 : ℤ) ≤ ((k : ℚ) * u1 / 6).floor :=
    (Int.floor_nonneg.2 (by positivity) : (0 : ℤ) ≤ ⌊(k : ℚ) * u1 / 6⌋)
  have hJ : ((J : ℕ) : ℚ) ≤ (k : ℚ) * u1 / 6 := by
    have : ((J : ℕ) : ℤ) = ((k : ℚ) * u1 / 6).floor := Int.toNat_of_nonneg hfl
    have h : ((((k : ℚ) * u1 / 6).floor : ℤ) : ℚ) ≤ (k : ℚ) * u1 / 6 := Int.floor_le _
    rw [← this] at h; exact_mod_cast h
  have ht0 : (0 : ℚ) ≤ k * u1 - 6 * (J : ℚ) := by linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr := arg_range 1 (k * u1 - 6 * (J : ℚ)) (k * u2 - 6 * (J : ℚ)) ((k : ℝ) * u - 6 * J) ht0
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  have hc := cosRange_sound _ _ _ hr.1 hr.2
  have e : cos ((k : ℝ) * (π / 3) * u) = cos (((1 : ℕ) : ℝ) * (π / 3) * ((k : ℝ) * u - 6 * J)) := by
    rw [show (k : ℝ) * (π / 3) * u = ((1 : ℕ) : ℝ) * (π / 3) * ((k : ℝ) * u - 6 * J) + J * (2 * π) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi]
  rw [e]; exact hc

lemma phiLoAux_le (c : ℕ → ℚ) (u1 u2 : ℚ) (u : ℝ) (h0 : 0 ≤ u1) (h1 : (u1 : ℝ) ≤ u) (h2 : u ≤ u2) :
    ∀ K, ((phiLoAux c u1 u2 K : ℚ) : ℝ) ≤
      u ^ 2 + (c 0 : ℝ) + ∑ k ∈ range K, (c (k + 1) : ℝ) * cos (((k + 1 : ℕ) : ℝ) * (π / 3) * u) := by
  intro K
  induction K with
  | zero =>
    simp only [phiLoAux, range_zero, sum_empty, add_zero]
    have : (0 : ℝ) ≤ u1 := by exact_mod_cast h0
    push_cast; nlinarith
  | succ K ih =>
    simp only [phiLoAux, sum_range_succ]
    push_cast
    have := cLo_le (c (K + 1)) _ _ (cosK_sound (K + 1) u1 u2 u h0 h1 h2)
    push_cast at this ih ⊢
    linarith

theorem phiOK_sound (c : ℕ → ℚ) (K : ℕ) :
    ∀ f u1 u2, phiOK c K f u1 u2 = true → 0 ≤ u1 → ∀ u : ℝ, (u1 : ℝ) ≤ u → u ≤ u2 →
      0 < Hamming.Phi (fun k => (c k : ℝ)) K u := by
  intro f
  induction f with
  | zero =>
    intro u1 u2 h h0 u hu1 hu2
    simp only [phiOK, decide_eq_true_eq] at h
    have := phiLoAux_le c u1 u2 u h0 hu1 hu2 K
    have h' : (0 : ℝ) < ((rdn (phiLoAux c u1 u2 K) : ℚ) : ℝ) := by exact_mod_cast h
    have := (Rat.cast_le (K := ℝ)).2 (rdn_le (phiLoAux c u1 u2 K))
    unfold Hamming.Phi; linarith
  | succ f ih =>
    intro u1 u2 h h0 u hu1 hu2
    simp only [phiOK] at h
    split_ifs at h with hp
    · have := phiLoAux_le c u1 u2 u h0 hu1 hu2 K
      have h' : (0 : ℝ) < ((rdn (phiLoAux c u1 u2 K) : ℚ) : ℝ) := by exact_mod_cast hp
      have := (Rat.cast_le (K := ℝ)).2 (rdn_le (phiLoAux c u1 u2 K))
      unfold Hamming.Phi; linarith
    · rw [Bool.and_eq_true] at h
      have hu12 : (0 : ℝ) ≤ u2 := le_trans (by exact_mod_cast h0) (hu1.trans hu2)
      have hm0 : (0 : ℚ) ≤ (u1 + u2) / 2 := by
        have : (0 : ℚ) ≤ u2 := by exact_mod_cast hu12
        linarith
      rcases le_total u (((u1 + u2) / 2 : ℚ) : ℝ) with hm | hm
      · exact ih _ _ h.1 h0 u hu1 hm
      · exact ih _ _ h.2 hm0 u hm hu2

/-- the two positivity certificates -/
def phiCheck : Bool := phiOK cq5 5 40 0 3 && phiOK cc 6 40 0 3

theorem phi_pos_of_check (hc : phiCheck = true) :
    (∀ u ∈ Icc (0 : ℝ) 3, 0 ≤ Hamming.Phi Hamming.c5 5 u) ∧
      (∀ u ∈ Icc (0 : ℝ) 3, 0 ≤ Hamming.Phi (fun k => (cc k : ℝ)) 6 u) := by
  unfold phiCheck at hc
  rw [Bool.and_eq_true] at hc
  have e : Hamming.c5 = fun k => ((cq5 k : ℚ) : ℝ) := by
    funext k
    match k with
    | 0 => simp [Hamming.c5, cq5]
    | 1 => simp [Hamming.c5, cq5]
    | 2 => simp [Hamming.c5, cq5]
    | 3 => simp [Hamming.c5, cq5]
    | 4 => simp [Hamming.c5, cq5]
    | k + 5 => simp [Hamming.c5, cq5]
  constructor
  · intro u hu; rw [e]
    exact (phiOK_sound cq5 5 40 0 3 hc.1 le_rfl u (by simpa using hu.1) (by simpa using hu.2)).le
  · intro u hu
    exact (phiOK_sound cc 6 40 0 3 hc.2 le_rfl u (by simpa using hu.1) (by simpa using hu.2)).le

end HCert
