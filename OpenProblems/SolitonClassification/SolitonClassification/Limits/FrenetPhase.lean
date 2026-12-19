import SolitonClassification.Limits.TangentWave

/-! # The exact Frenet identity before the change of independent variable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def direction (t : ℝ) := relative t*r.basis t
def heading (t : ℝ) := waveAngle t+r.psi t
def curvature (t : ℝ) := √2*r.A*M (t+crest)/u r.z t

theorem direction_eq (t : ℝ) : r.direction t=spin (r.heading t) := by
  rw [direction,heading,spin_add,relative_eq];rfl

theorem unit (t : ℝ) : ‖r.direction t‖=1 := by rw [r.direction_eq,spin_unit]

theorem angular_velocity (t : ℝ) :
    2*M (t+crest)+r.e*twist r.z t=r.speed t*r.curvature t := by
  have s : √2*(r.e*r.A^2)=2 := by rw [r.scale,←sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [speed,curvature,twist_eq,lapse_eq]
  have p := r.up t
  field_simp
  linear_combination -M (t+crest)*h r.z t*s - 2*M (t+crest)*r.regular.h_eq t

theorem direction_d (t : ℝ) :
    HasDerivAt r.direction (((r.speed t*r.curvature t:ℝ):ℂ)*Complex.I*r.direction t) t := by
  apply ((relative_d _).mul (r.basis_d t)).congr_deriv
  rw [←r.angular_velocity,direction]
  push_cast
  ring

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.angular_velocity
#print axioms ClosedSimilarity.Limits.Branch.ArcData.direction_d
