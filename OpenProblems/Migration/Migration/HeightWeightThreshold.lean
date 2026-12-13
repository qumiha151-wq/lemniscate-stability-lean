import Migration.HeightWeightControl

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow
open Flow.SmoothPeriodicImmersion

namespace HeightWeight


/-- Concrete sufficient bounds in the rotated and translated coordinates.
The cost uses ordinary arclength, without dividing by the period. -/
theorem numerical {y h d l : ℝ}
    (hi : h ≤ -(7/1000)) (cost : d ≤ 1/200000) (len : l ≤ 60)
    (compare : Real.exp (320000*y) ≤ (600:ℝ)^2 *
      (l * Real.exp (320000*h) *
        Real.exp ((320000*600+400*600^2)*d))) :
    y < -(1/1000) := by
  have a : (600:ℝ)^2*l < Real.exp 240 := by
    have b : (49:ℝ) ≤ Real.exp 48 := by linarith only [Real.add_one_le_exp 48]
    have e : Real.exp 240 = (Real.exp 48)^5 := by
      rw [←Real.exp_nat_mul]
      norm_num
    rw [e]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) b 5)
    linarith only [len]
  have b : Real.exp (320000*y) < Real.exp (320000*(-(1/1000))) := by
    apply compare.trans_lt
    rw [←mul_assoc,←mul_assoc, mul_assoc ((600:ℝ)^2*l),←Real.exp_add]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right a (Real.exp_pos _))
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [hi,cost]
  linarith only [Real.exp_lt_exp.mp b]

end HeightWeight

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeightWeight.numerical
