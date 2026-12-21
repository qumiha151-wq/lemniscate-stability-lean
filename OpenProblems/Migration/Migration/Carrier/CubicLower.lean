import Migration.Carrier.GlobalCube

/-! # Sharp scaling of the lower cubic moment bound via two Cauchy inequalities -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

theorem first_moment :
    A.total (fun s => |A.k s|)^2 ≤ A.len * (2*A.energy) := by
  have a := A.mean_square A.ck.abs
  simp only [sq_abs] at a
  rw [energy,mul_div_cancel₀ _ two_ne_zero]
  exact a

theorem second_moment :
    (2*A.energy)^2 ≤ A.total (fun s => |A.k s|) * A.cube := by
  let f := fun s => √|A.k s|
  have d := A.cauchy (f := f) (g := fun s => f s * |A.k s|) A.ck.abs.sqrt
    (A.ck.abs.sqrt.mul A.ck.abs)
  have z (s : ℝ) : f s ^2 = |A.k s| := Real.sq_sqrt (abs_nonneg _)
  have e (s : ℝ) : f s * (f s * |A.k s|) = A.k s^2 := by
    rw [← mul_assoc,← sq,z,← sq,sq_abs]
  have g (s : ℝ) : (f s * |A.k s|)^2 = |A.k s|^3 := by
    rw [mul_pow,z]; ring
  simp only [e,z,g] at d
  rw [energy,mul_div_cancel₀ _ two_ne_zero]
  exact d

theorem cube_lower : (2*A.energy)^3 ≤ A.len * A.cube^2 := by
  have p := A.energy_nn
  rcases p.eq_or_lt with r|r
  · rw [← r]; simpa using mul_nonneg A.len_pos.le (sq_nonneg A.cube)
  have t := pow_le_pow_left₀ (sq_nonneg _) A.second_moment 2
  rw [mul_pow _ A.cube] at t
  have v := t.trans (mul_le_mul_of_nonneg_right A.first_moment (sq_nonneg _))
  apply le_of_mul_le_mul_left _ r
  linarith

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.cube_lower
