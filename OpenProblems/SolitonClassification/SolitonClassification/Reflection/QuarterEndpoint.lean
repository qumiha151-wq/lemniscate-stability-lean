import SolitonClassification.Reflection.AveragedIntegral

/-! # The averaged quarter point and its exact transverse derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def far (t : ℝ) : State := ((0,-D/t),(t^2,π/2),defect t)

variable {t : ℝ} (d : 0<t)
include d

theorem orbit_zero : orbit t 0=initial t := by
  simp only [orbit,initial,abscissa,ordinate,width,weight,accumulation,bearing_zero d,
    anomaly_zero d,weight_sq,x,y,mul_zero,cos_zero,sin_zero,cumulative,
    intervalIntegral.integral_same,zero_div,zero_pow (by decide : (2:ℕ)≠0),add_zero,one_pow,mul_one]
  rw [amplitude,major]
  have e : D*(1-t^2)/(2*t)-D*(1+t^2)/(2*t)= -D*t := by field_simp;ring
  rw [e]

theorem orbit_quarter : orbit t (quarterMass t)=far t := by
  have e : amplitude t*(-1)-major t= -D/t := by
    rw [amplitude,major]
    field_simp;ring
  simp only [orbit,far,abscissa,ordinate,width,weight,accumulation,bearing_quarter d,
    anomaly_quarter d,weight_sq,x,y,cos_pi_div_two,sin_pi_div_two,mul_div_cancel₀ π
      (by norm_num : (2:ℝ)≠0),sin_pi,cos_pi,zero_pow (by decide : (2:ℕ)≠0),
    one_pow,mul_one,zero_add,mul_zero,cumulative,defect,e]
theorem transverse :
    HasDerivAt (abscissa t) (-2*amplitude t*(omega0*t/(t^2)^2)) (quarterMass t) := by
  apply (((bearing_d d (quarterMass t)).const_mul 2).sin.const_mul (amplitude t)).congr_deriv
  rw [bearing_quarter d,anomaly_quarter d,show (2:ℝ)*(π/2)=π by ring,cos_pi,
    weight,weight_sq,cos_pi_div_two,sin_pi_div_two]
  ring

theorem transverse_neg (l : t<1) : deriv (abscissa t) (quarterMass t)<0 := by
  rw [(transverse d).deriv]
  have v := amp_pos (t:=t) ⟨d,l⟩
  have := omega0_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) v) (by positivity)

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.orbit_zero
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.orbit_quarter
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.transverse_neg
