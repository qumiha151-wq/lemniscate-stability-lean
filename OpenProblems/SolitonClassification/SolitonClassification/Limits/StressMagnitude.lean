import SolitonClassification.Limits.SlowMotion

/-! # The stress norm and its exact rate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


def r (t : ℝ) := √(2*z.w t)
def m (t : ℝ) := z.K t/z.r t
def v (t : ℝ) := z.J t/z.w t
def clock (t : ℝ) := z.h*z.r t/2-z.m t*z.F t/(2*z.w t)

theorem w_nn (t : ℝ) : 0≤z.w t := norm_nonneg _
theorem r_c : Continuous z.r := ((z.w_c.const_mul 2).sqrt)
theorem r_sq (t : ℝ) : z.r t^2=2*z.w t :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (z.w_nn _))

theorem r_pos (p : 0<z.w t) : 0<z.r t := Real.sqrt_pos.mpr (by positivity)

theorem w_sq (t : ℝ) : z.w t^2=(z.K t^2/2)^2+z.J t^2 := by
  rw [w,W,norm_mul,z.unit,mul_one,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw [pow_two]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem w_d (p : 0<z.w t) : HasDerivAt z.w (z.v t*z.F t) t := by
  have e : 0<(z.K t^2/2)^2+z.J t^2 := by rw [←z.w_sq];positivity
  have b := (((((z.dK t).pow 2).div_const 2).pow 2).add ((z.dJ t).pow 2)).sqrt e.ne'
  have c (s : ℝ) : √((z.K s^2/2)^2+z.J s^2)=z.w s := by
    rw [←z.w_sq,Real.sqrt_sq (z.w_nn s)]
  simp only [Pi.add_apply,Pi.pow_apply,c] at b
  apply b.congr_deriv
  unfold v
  field_simp
  ring

theorem r_d (p : 0<z.w t) :
    HasDerivAt z.r (z.v t*z.F t/z.r t) t := by
  apply (((z.w_d p).const_mul 2).sqrt (by positivity)).congr_deriv
  unfold r;ring

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.w_sq
#print axioms ClosedSimilarity.Limits.Motion.w_d
#print axioms ClosedSimilarity.Limits.Motion.r_d
