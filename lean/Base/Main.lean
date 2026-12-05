import Base.Cert.Check
import Base.Cert.PhiCheck
import Base.RegimeL
import Base.Hamming

/-!
# The Fang–Huang inequality, its equality case, and the Hamming corollary
-/

open Real Set Finset HCert

namespace HCert

/-- DISCLOSED second use of `native_decide`: the `Φ₅`, `Φ₆` positivity certificate. -/
theorem phiCheck_ok : phiCheck = true := by native_decide

lemma beta_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i ∈ univ.filter (fun i => 1 / 2 < x i), x i ^ 2 = mass x 2 + mass x 3 + mass x 4 := by
  simp only [mass, C, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cls
  split_ifs <;> first | rfl | (simp_all; done) | (exfalso; linarith) | (norm_num at *) | skip
  all_goals linarith

end HCert

namespace Hamming

theorem middle {n : ℕ} (a : Fin n → ℝ) (h1 : ∀ i, |a i| ≤ 1) (hs : ∑ i, a i ^ 2 = 4)
    (hβ : 3 / 2 < ∑ i ∈ univ.filter (fun i => 1 / 2 < |a i|), a i ^ 2)
    (hL : ∀ T : Finset (Fin n), T.card = 4 → ∑ i ∈ T, a i ^ 2 < 23 / 6) :
    Esign (fun ε => hinge (rsum a ε)) < 1 / 8 := by
  set x : Fin n → ℝ := fun i => |a i|
  have hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨abs_nonneg _, h1 i⟩
  have ht : ∑ i, x i ^ 2 = 4 := by simp only [x, sq_abs]; exact hs
  have hβ' : (3 / 2 : ℝ) < mass x 2 + mass x 3 + mass x 4 := by
    rw [← beta_eq]; simpa only [x, sq_abs] using hβ
  have hL' : (C x 4).card = 4 → mass x 4 < 23 / 6 := by
    intro h4; have := hL _ h4; simpa only [mass, x, sq_abs] using this
  have hF := middle_of_check checkAll_ok hb ht hβ' hL'
  have hM := majorant (fun k => ((cc k : ℚ) : ℝ)) 6 (phi_pos_of_check phiCheck_ok).2 a hs
  have e : Fval x = 4 + ((cc 0 : ℚ) : ℝ) +
      ∑ k ∈ range 6, ((cc (k + 1) : ℚ) : ℝ) * pk (k + 1) a := by
    unfold Fval pk
    refine congrArg (fun s => 4 + ((cc 0 : ℚ) : ℝ) + s) (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg (fun p => ((cc (k + 1) : ℚ) : ℝ) * p) (Finset.prod_congr rfl fun i _ => ?_)
    exact (cos_mul_abs _ _).symm
  linarith

theorem main_cases {n : ℕ} (a : Fin n → ℝ) (h1 : ∀ i, |a i| ≤ 1) (hs : ∑ i, a i ^ 2 = 4) :
    Esign (fun ε => hinge (rsum a ε)) ≤ 1 / 8 ∧
      (Esign (fun ε => hinge (rsum a ε)) = 1 / 8 →
        ∃ S : Finset (Fin n), S.card = 4 ∧ (∀ i ∈ S, |a i| = 1) ∧ ∀ i ∉ S, a i = 0) := by
  by_cases hL : ∃ T : Finset (Fin n), T.card = 4 ∧ 23 / 6 ≤ ∑ i ∈ T, a i ^ 2
  · obtain ⟨T, hT, hTs⟩ := hL
    obtain ⟨hle, heq⟩ := regimeL a h1 hs T hT hTs
    exact ⟨hle, fun h => ⟨T, hT, heq h⟩⟩
  · push Not at hL
    have hlt : Esign (fun ε => hinge (rsum a ε)) < 1 / 8 := by
      by_cases hS : ∑ i ∈ univ.filter (fun i => 1 / 2 < |a i|), a i ^ 2 ≤ 3 / 2
      · exact regimeS (phi_pos_of_check phiCheck_ok).1 a h1 hs hS
      · push Not at hS
        exact middle a h1 hs hS hL
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

/-- **Fang–Huang inequality**: `E(|Σ ε_i a_i| − 3)_+ ≤ 1/8`. -/
theorem fang_huang : FHIneq := fun _ a h1 hs => (main_cases a h1 hs).1

/-- **Equality case**: exactly four `|a_i| = 1`, the rest `0`. -/
theorem fang_huang_eq : FHEq := fun _ a h1 hs =>
  ⟨(main_cases a h1 hs).2, fun ⟨S, hS, hon, hoff⟩ => extremal_eq a S hS hon hoff⟩

/-- **Hamming corollary**: a family of `2^(n-4)` vertices of the cube has average pairwise
distance at least `(n-4)/2`. -/
theorem hamming_avgDist {n : ℕ} (hn : 4 ≤ n) (F : Finset (Fin n → Bool))
    (hF : F.card = 2 ^ (n - 4)) : ((n : ℝ) - 4) / 2 ≤ avgDist F :=
  avgDist_ge_of_FH fang_huang hn F hF

/-- equality holds exactly for subcubes of codimension 4 -/
theorem hamming_avgDist_eq_iff {n : ℕ} (hn : 4 ≤ n) (F : Finset (Fin n → Bool))
    (hF : F.card = 2 ^ (n - 4)) :
    avgDist F = ((n : ℝ) - 4) / 2 ↔ ∃ S : Finset (Fin n), ∃ b : Fin n → Bool,
      S.card = 4 ∧ F = subcube S b :=
  avgDist_eq_iff_of_FH fang_huang fang_huang_eq hn F hF

end Hamming

#print axioms Hamming.fang_huang
#print axioms Hamming.fang_huang_eq
#print axioms Hamming.hamming_avgDist
#print axioms Hamming.hamming_avgDist_eq_iff
