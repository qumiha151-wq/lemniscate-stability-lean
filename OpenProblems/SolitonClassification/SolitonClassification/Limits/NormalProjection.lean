import SolitonClassification.Limits.BendingPhase

/-! # Identify the force with minus the physical normal support -/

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

theorem projection (t : ℝ) :
    r.point t*conj (r.direction t)=(r.A:ℂ)*r.offset t*conj (relative t) := by
  have d : r.basis t*conj (r.basis t)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,r.basis_unit,one_pow,Complex.ofReal_one]
  rw [point,direction,map_mul]
  calc
    _ = (r.A:ℂ)*r.offset t*conj (relative t)*(r.basis t*conj (r.basis t)) := by ring
    _ = _ := by rw [d,mul_one]

theorem normal_support (t : ℝ) :
    r.A*force r.z t= -(- (r.point t).re*(r.direction t).im+(r.point t).im*(r.direction t).re) := by
  have i := congrArg Complex.im (r.projection t)
  rw [force_eq]
  simp only [relative,offset,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_two] at i
  linear_combination i

theorem dilation (t : ℝ) :
    r.acceleration t+r.curvature t^3/2=
      -(- (r.point t).re*(r.direction t).im+(r.point t).im*(r.direction t).re) := by
  rw [acceleration,sub_add_cancel,r.normal_support]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.dilation
