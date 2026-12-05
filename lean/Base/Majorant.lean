import Base.Rademacher

/-!
# The majorant principle (Lemma 3.1 of the paper)

`Φ(u) = u² + c₀ + Σ_{k=1}^K c_k cos(k π u / 3)`. If `Φ ≥ 0` on `[0,3]` then `Φ ≥ 12 h` on `ℝ`, and
`12 E h(X) ≤ 4 + c₀ + Σ c_k Π_i cos(k π a_i / 3)` whenever `Σ a_i² = 4`.
-/

open Finset Real

namespace Hamming

/-- the trigonometric majorant with coefficients `c 0, c 1, …, c K` -/
noncomputable def Phi (c : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  u ^ 2 + c 0 + ∑ k ∈ range K, c (k + 1) * cos (((k + 1 : ℕ) : ℝ) * (π / 3) * u)

/-- `p_k(a) = Π_i cos(k π a_i / 3)` -/
noncomputable def pk {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℝ := ∏ i, cos ((k : ℝ) * (π / 3) * a i)

lemma Phi_neg (c : ℕ → ℝ) (K : ℕ) (u : ℝ) : Phi c K (-u) = Phi c K u := by
  simp [Phi, mul_neg, cos_neg]

lemma Phi_abs (c : ℕ → ℝ) (K : ℕ) (u : ℝ) : Phi c K |u| = Phi c K u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]; exact Phi_neg c K u

lemma Phi_shift (c : ℕ → ℝ) (K : ℕ) (u : ℝ) : Phi c K u = Phi c K (u - 6) + 12 * (u - 3) := by
  simp only [Phi]
  have : ∀ k ∈ range K, c (k + 1) * cos (((k + 1 : ℕ) : ℝ) * (π / 3) * (u - 6)) =
      c (k + 1) * cos (((k + 1 : ℕ) : ℝ) * (π / 3) * u) := by
    intro k _
    have : ((k + 1 : ℕ) : ℝ) * (π / 3) * (u - 6) =
        ((k + 1 : ℕ) : ℝ) * (π / 3) * u - ((k + 1 : ℕ) : ℝ) * (2 * π) := by ring
    rw [this, cos_sub_nat_mul_two_pi]
  rw [sum_congr rfl this]
  ring

lemma Phi_ge_aux (c : ℕ → ℝ) (K : ℕ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 3, 0 ≤ Phi c K u) :
    ∀ m : ℕ, ∀ u : ℝ, 3 ≤ u → u ≤ 9 + 6 * m → 12 * (u - 3) ≤ Phi c K u := by
  intro m
  induction m with
  | zero =>
    intro u h1 h2
    rw [Phi_shift c K u, ← Phi_abs c K (u - 6)]
    have : 0 ≤ Phi c K |u - 6| := hpos _ ⟨abs_nonneg _, by rw [abs_le]; constructor <;> push_cast at h2 <;> linarith⟩
    linarith
  | succ m ih =>
    intro u h1 h2
    by_cases h : u ≤ 9 + 6 * m
    · exact ih u h1 h
    · simp only [not_le] at h
      rw [Phi_shift c K u]
      have := ih (u - 6) (by linarith) (by push_cast at h2 ⊢; linarith)
      linarith

theorem Phi_ge_hinge (c : ℕ → ℝ) (K : ℕ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 3, 0 ≤ Phi c K u) (u : ℝ) :
    12 * hinge u ≤ Phi c K u := by
  rw [← Phi_abs]
  unfold hinge
  rcases le_total (|u|) 3 with h | h
  · rw [max_eq_right (by linarith)]
    simpa using hpos _ ⟨abs_nonneg _, h⟩
  · rw [max_eq_left (by linarith)]
    refine Phi_ge_aux c K hpos (⌈|u|⌉₊) _ h ?_
    have := Nat.le_ceil (|u|)
    linarith

theorem Esign_Phi {n : ℕ} (c : ℕ → ℝ) (K : ℕ) (a : Fin n → ℝ) (hs : ∑ i, a i ^ 2 = 4) :
    Esign (fun ε => Phi c K (rsum a ε)) = 4 + c 0 + ∑ k ∈ range K, c (k + 1) * pk (k + 1) a := by
  simp only [Phi]
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → (Fin n → Bool) → ℝ),
      Esign (fun ε => ∑ k ∈ s, g k ε) = ∑ k ∈ s, Esign (g k) := by
    intro s g
    simp only [Esign, ← sum_div]
    rw [sum_comm]
  rw [Esign_add, Esign_add, Esign_rsum_sq, hs, Esign_const, hsum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Esign_const_mul, Esign_cos]
  rfl

/-- the majorant principle -/
theorem majorant {n : ℕ} (c : ℕ → ℝ) (K : ℕ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 3, 0 ≤ Phi c K u)
    (a : Fin n → ℝ) (hs : ∑ i, a i ^ 2 = 4) :
    12 * Esign (fun ε => hinge (rsum a ε)) ≤ 4 + c 0 + ∑ k ∈ range K, c (k + 1) * pk (k + 1) a := by
  rw [← Esign_Phi c K a hs, ← Esign_const_mul]
  exact Esign_mono fun ε => Phi_ge_hinge c K hpos _

end Hamming
