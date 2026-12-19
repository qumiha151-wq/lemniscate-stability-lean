import SolitonClassification.Limits.PositionPhase

/-! # The first and second derivatives of curvature satisfy the pure dilation law -/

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

def slope (t : ℝ) := r.A^2*V (t+crest)/u r.z t^2
def acceleration (t : ℝ) := r.A*force r.z t-r.curvature t^3/2

theorem curvature_d (t : ℝ) :
    HasDerivAt r.curvature (r.speed t*r.slope t) t := by
  have j := r.up t
  have p := r.pos
  have b := r.ep
  have d := (M_d _).comp t ((hasDerivAt_id' t).add_const crest)
  apply ((d.const_mul (√2*r.A)).div (r.regular.u_d t) j.ne').congr_deriv
  simp only [speed,slope,lapse_eq,Function.comp_apply,mul_one]
  rw [←r.scale]
  field_simp
  linear_combination -2*V (t+crest)*r.regular.h_eq t

theorem slope_d (t : ℝ) :
    HasDerivAt r.slope (r.speed t*r.acceleration t) t := by
  have j := r.up t
  have p := r.pos
  have b := r.ep
  have d := (V_d _).comp t ((hasDerivAt_id' t).add_const crest)
  apply ((d.const_mul (r.A^2)).div ((r.regular.u_d t).pow 2)
    (pow_ne_zero _ j.ne')).congr_deriv
  simp only [speed,acceleration,curvature,lapse_eq,Function.comp_apply,mul_one,Pi.pow_apply]
  field_simp
  have a : r.e*r.A^2*(√2)^3=4 := by
    rw [r.scale,←pow_succ',show (√2:ℝ)^4=((√2)^2)^2 by ring,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  linear_combination
    M (t+crest)^3*h r.z t*a +
    4*M (t+crest)^3*r.regular.h_eq t +
    2*u r.z t^3*r.e*force r.z t*h r.z t*oval (t+crest)

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.curvature_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.slope_d
