import SolitonClassification.Limits.TangentFrame

/-! # The relative angular speed of the Frenet and stress frames -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


def cosine (t : ℝ) := z.m t^2
def twist (t : ℝ) := z.cosine t*z.F t/z.w t
def relative (t : ℝ) := z.h*z.K t-z.twist t

theorem angle_sum (i : 0<z.w t) : z.cosine t^2+z.v t^2=1 := by
  rw [cosine,←pow_mul];exact z.normalized i

theorem relative_phase (i : 0<z.w t) : 2*z.m t*z.clock t=z.relative t := by
  have a := z.r_pos i
  rw [clock,relative,twist,cosine,m]
  field_simp

theorem cosine_d (i : 0<z.w t) :
    HasDerivAt z.cosine (z.v t*z.relative t) t := by
  apply ((z.m_d i).pow 2).congr_deriv
  rw [←z.relative_phase i]
  norm_num;ring

theorem v_relative (i : 0<z.w t) :
    HasDerivAt z.v (-(z.cosine t)*z.relative t) t := by
  apply (z.v_d i).congr_deriv
  rw [←z.relative_phase i,cosine];ring

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.cosine_d
#print axioms ClosedSimilarity.Limits.Motion.v_relative
