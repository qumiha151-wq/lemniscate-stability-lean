import SolitonClassification.Limits.StressMagnitude
import SolitonClassification.Limits.OscillatorLift

/-! # Exact clock change on every positive-stress interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


theorem m_d (p : 0<z.w t) : HasDerivAt z.m (z.v t*z.clock t) t := by
  have i := z.r_pos p
  apply ((z.dK t).div (z.r_d p) i.ne').congr_deriv
  unfold clock m v
  field_simp
  ring_nf
  simp only [show z.r t^4=(2*z.w t)^2 by rw [←z.r_sq];ring,z.r_sq]
  ring

theorem v_d (p : 0<z.w t) : HasDerivAt z.v (-2*z.m t^3*z.clock t) t := by
  have i := z.r_pos p
  apply ((z.dJ t).div (z.w_d p) p.ne').congr_deriv
  unfold clock m v
  field_simp
  simp only [show z.r t^4=4*z.w t^2 by rw [show 4=2*2 from rfl, pow_mul,z.r_sq];ring,z.r_sq]
  linear_combination 8*z.F t*z.w t^2*z.w_sq t

theorem normalized (p : 0<z.w t) : z.m t^4+z.v t^2=1 := by
  unfold m v
  rw [div_pow,show z.r t^4=(2*z.w t)^2 by rw [←z.r_sq];ring]
  field_simp
  linarith [z.w_sq t]

theorem lift {a b : ℝ} (h : a<b) (p : ∀ t ∈ Icc a b, 0<z.w t) :
    ∃ g : ℝ → ℝ, ∀ s ∈ Icc a b,
      HasDerivAt g (z.clock s) s ∧ M (g s)=z.m s ∧ V (g s)=z.v s := by
  apply oscillator_lift h _ (fun s e => z.m_d (p s e))
    (fun s e => z.v_d (p s e)) (fun s e => z.normalized (p s e))
  have d : ContinuousOn z.m (Icc a b) := fun s e =>
    (z.m_d (p s e)).continuousAt.continuousWithinAt
  exact ((z.r_c.const_mul _).div_const _).continuousOn.sub
    ((d.mul z.F_c.continuousOn).div (z.w_c.const_mul _).continuousOn
     fun s e => mul_ne_zero two_ne_zero (p s e).ne')

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.m_d
#print axioms ClosedSimilarity.Limits.Motion.v_d
#print axioms ClosedSimilarity.Limits.Motion.lift
