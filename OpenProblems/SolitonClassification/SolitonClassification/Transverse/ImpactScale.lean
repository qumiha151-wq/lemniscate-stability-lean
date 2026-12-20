import SolitonClassification.Transverse.FrozenModel

/-! # The frozen amplitude and the physical square-root stress in the same units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport

def innerAmp (a : Phase) := √((a 0^2/2)^2+a 1^2)
def innerArea (a : Phase) := a 0^2/2*a 2-a 1*a 3
def impact (a : Phase) := innerArea a/√(2*innerAmp a)

theorem innerAmp_c : Continuous innerAmp := by unfold innerAmp;fun_prop

theorem impact_c {a : Phase} (p : 0 < innerAmp a) : ContinuousAt impact a := by
  apply ContinuousAt.div
  · unfold innerArea
    fun_prop
  · exact (innerAmp_c.const_mul (2:ℝ)).sqrt.continuousAt
  · exact (Real.sqrt_pos.mpr (mul_pos two_pos p)).ne'

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem inner_K (t : ℝ) :
    p.innerState t 0 = p.z.R^2*p.flow.K (p.innerTime t) := by
  have := p.z.pos
  change p.z.x.k (p.markTime t)/p.z.R =
    p.z.R^2*(p.z.x.k (p.markTime t)/p.z.R^3)
  field_simp

theorem inner_V (t : ℝ) :
    p.innerState t 1 = p.z.R^4*p.flow.J (p.innerTime t) := by
  have := p.z.pos
  change p.z.x.v (p.markTime t)/p.z.R^2 =
    p.z.R^4*(p.z.x.v (p.markTime t)/p.z.R^6)
  field_simp

theorem inner_amp (t : ℝ) :
    innerAmp (p.innerState t) = p.z.R^4*p.flow.w (p.innerTime t) := by
  have h := p.flow.w_nn (p.innerTime t)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,p.flow.w_sq,p.inner_K,p.inner_V]
  ring

theorem inner_root (t : ℝ) :
    √(2*innerAmp (p.innerState t)) = p.z.R^2*p.flow.r (p.innerTime t) := by
  rw [p.inner_amp,mul_left_comm,Real.sqrt_mul (by positivity),
    show p.z.R^4=(p.z.R^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rfl

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.inner_root
