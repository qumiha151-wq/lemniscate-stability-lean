import SolitonClassification.Limits.PhaseShift

/-! # Recover the full physical support from the reduced loads -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem scaled_force_formula (x : ℝ) :
    p.A*p.slow.F x= -p.a*p.c.normalSupport (p.arcAt x)-p.b*p.c.tangentSupport (p.arcAt x) := by
  rw [←p.law,p.c.positionForce_eq]
  exact mul_div_cancel₀ _ p.Ap.ne'

theorem scaled_tangent_formula (x : ℝ) :
    p.A*p.tangential x=p.a*p.c.tangentSupport (p.arcAt x)-p.b*p.c.normalSupport (p.arcAt x) :=
  mul_div_cancel₀ (p.orbit.G (p.arcAt x)) p.Ap.ne'

theorem recover_load {s t : ℝ}
    (f : p.slow.F t=p.slow.F s) (g : p.tangential t=p.tangential s) :
    p.c.normalSupport (p.arcAt t)=p.c.normalSupport (p.arcAt s) ∧
    p.c.tangentSupport (p.arcAt t)=p.c.tangentSupport (p.arcAt s) := by
  have i := (p.scaled_force_formula t).symm.trans
    ((congrArg (p.A*·) f).trans (p.scaled_force_formula s))
  have j := (p.scaled_tangent_formula t).symm.trans
    ((congrArg (p.A*·) g).trans (p.scaled_tangent_formula s))
  have k : p.a^2+p.b^2≠0 := by have := p.ap;positivity
  constructor
  · apply mul_left_cancel₀ k
    linear_combination -p.a*i-p.b*j
  apply mul_left_cancel₀ k
  linear_combination -p.b*i+p.a*j

theorem recover_coordinates {s t : ℝ} (i : 0<p.slow.w t) (j : 0<p.slow.w s)
    (m : p.slow.m t=p.slow.m s) (v : p.slow.v t=p.slow.v s)
    (w : p.slow.w t=p.slow.w s) (x : p.along t=p.along s) (y : p.across t=p.across s) :
    p.c.k (p.arcAt t)=p.c.k (p.arcAt s) ∧ p.c.v (p.arcAt t)=p.c.v (p.arcAt s) ∧
    p.c.normalSupport (p.arcAt t)=p.c.normalSupport (p.arcAt s) ∧
    p.c.tangentSupport (p.arcAt t)=p.c.tangentSupport (p.arcAt s) := by
  have r : p.slow.r t=p.slow.r s := by rw [Motion.r,Motion.r,w]
  refine ⟨?_,?_,p.recover_load ?_ ?_⟩
  · rw [Motion.m,Motion.m,r] at m
    exact (div_left_inj' p.Ap.ne').mp ((div_left_inj' (p.slow.r_pos j).ne').mp m)
  · rw [Motion.v,Motion.v,w] at v
    exact (div_left_inj' (pow_ne_zero 2 p.Ap.ne')).mp ((div_left_inj' j.ne').mp v)
  · rw [p.normal_load i,p.normal_load j,x,y,v,Motion.cosine,Motion.cosine,m]
  rw [p.tangent_load i,p.tangent_load j,x,y,v,Motion.cosine,Motion.cosine,m]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.recover_coordinates
