import SolitonClassification.Limits.FrenetPhase

/-! # The constructed centered position has the prescribed unit tangent -/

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

def offset (t : ℝ) := (chi r.z t:ℂ)+(eta r.z t:ℂ)*Complex.I
def point (t : ℝ) := (r.A:ℂ)*r.offset t*r.basis t

theorem offset_d (t : ℝ) : HasDerivAt r.offset
    ((r.e:ℂ)*((lapse r.z t:ℂ)*relative t-r.offset t*Complex.I*twist r.z t)) t := by
  apply ((r.regular.chi_d t).ofReal_comp.add
    ((r.regular.eta_d t).ofReal_comp.mul_const Complex.I)).congr_deriv
  simp only [offset,relative]
  push_cast
  linear_combination (r.e:ℂ)*(eta r.z t:ℂ)*(twist r.z t:ℂ)*Complex.I_sq

theorem point_d (t : ℝ) :
    HasDerivAt r.point ((r.speed t:ℂ)*r.direction t) t := by
  apply (((r.offset_d t).const_mul (r.A:ℂ)).mul (r.basis_d t)).congr_deriv
  rw [direction,speed]
  push_cast
  ring

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.point_d
