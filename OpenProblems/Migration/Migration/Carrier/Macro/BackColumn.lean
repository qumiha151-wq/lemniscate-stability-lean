import Migration.Carrier.Macro.RapidMatrix

/-! # Polynomial decay of adjoint columns with the correct differential loss -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {p q k : ℕ} {Z : Slot → Slot → ℝ}

variable {R C : ℝ} {u v : Slot → ℝ}

theorem back_point (i j : Slot) {F G B R : ℝ}
    (f : 0 ≤ F) (g : 0 ≤ G)
    (e : size i^(k+q)*F ≤ R) (y : size j^p * G ≤ B*size j^q) :
    size j^(k+p)*(F*G) ≤ wt (i.2-j.2)^(k+q)*B*R := by
  have w := pow_le_pow_left₀ (size_pos j).le (slots_back i j) (k+q)
  rw [mul_pow] at w
  have a := mul_le_mul_of_nonneg_right w f
  rw [mul_assoc] at a
  have b := a.trans (mul_le_mul_of_nonneg_left e (pow_nonneg (wt_pos _).le _))
  have d : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((mul_nonneg (pow_nonneg (size_pos _).le _) g).trans y) (pow_pos (size_pos _) _)
  have z := mul_le_mul_of_nonneg_left y (mul_nonneg (pow_nonneg (size_pos j).le k) f)
  rw [pow_add] at b ⊢
  linarith only [z,mul_le_mul_of_nonneg_left b d]

theorem MatrixBound.back (h : MatrixBound p q Z)
    (n : ∀ i, 0 ≤ u i) (r : 0 ≤ R) (e : ∀ i, size i^(k+q)*u i ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, Summable (fun i => u i * Z i j) ∧
      size j^(k+p)*(∑' i, u i * Z i j) ≤ C := by
  obtain ⟨M,s,y⟩ := h.control (k+q)
  refine ⟨2*mom M (k+q)*R, mul_nonneg (mul_nonneg (by norm_num) s.nonneg) r,fun j => ?_⟩
  have b := slot_column (u:=fun i => size j^(k+p)*(u i*Z i j))
    (fun i => mul_nonneg (pow_nonneg (size_pos _).le _) (mul_nonneg (n i) (h.nn _ _)))
    j s (B:=R) (fun i => back_point i j (n i) (h.nn _ _) (e i) (y i j))
  rw [tsum_mul_left] at b
  exact ⟨(summable_mul_left_iff (pow_pos (size_pos j) (k+p)).ne').mp b.1,b.2⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.MatrixBound.back
