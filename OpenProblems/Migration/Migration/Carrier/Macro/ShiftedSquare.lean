import Migration.Carrier.Macro.AdjointControl

/-! # A nonvanishing quadratic model for all input frequencies including zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

def magnitude (m : ℤ) : ℝ := 1+(m:ℝ)^2

def speed (j : Slot) := sign j.1 * magnitude j.2

theorem mag_pos (m : ℤ) : 0 < magnitude m := by unfold magnitude; positivity

theorem speed_abs (j : Slot) : |speed j| = magnitude j.2 := by
  rw [speed,abs_mul,sign_abs,one_mul,abs_of_pos (mag_pos _)]

theorem mag_square (j : Slot) : size j ^ 2 ≤ 2*|speed j| := by
  rw [speed_abs,size,wt,magnitude]
  nlinarith only [sq_nonneg (|(j.2:ℝ)|-1),sq_abs (j.2:ℝ)]

theorem diff_power (n : ℤ) : diffSymbol n ^ 2 = -(n:ℂ)^2 := by
  simp [diffSymbol,mul_pow,Complex.I_sq]

theorem mag_change (n m : ℤ) :
    ‖diffSymbol n^2 + (magnitude m:ℂ)‖ ≤ 2*wt (n-m)^2 * wt m := by
  rw [diff_power,show -(n:ℂ)^2+(magnitude m:ℂ) =
    (1:ℂ) - ((n-m:ℤ):ℂ)*(((n-m:ℤ):ℂ)+2*(m:ℂ)) by unfold magnitude; push_cast; ring]
  apply (norm_sub_le ..).trans
  rw [norm_one,norm_mul,Complex.norm_intCast]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg _))).trans
  rw [norm_mul,Complex.norm_two,Complex.norm_intCast,Complex.norm_intCast]
  unfold wt
  nlinarith only [abs_nonneg ((n-m:ℤ):ℝ),sq_nonneg |((n-m:ℤ):ℝ)|,abs_nonneg (m:ℝ),
    mul_nonneg (abs_nonneg ((n-m:ℤ):ℝ)) (abs_nonneg (m:ℝ)),
    mul_nonneg (sq_nonneg |((n-m:ℤ):ℝ)|) (abs_nonneg (m:ℝ))]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.mag_square
#print axioms MigrationGeometry.Carrier.Macro.mag_change
