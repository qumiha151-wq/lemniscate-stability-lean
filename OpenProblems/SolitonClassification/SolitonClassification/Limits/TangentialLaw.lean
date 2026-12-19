import SolitonClassification.Limits.LocalEquation
import SolitonClassification.Limits.SupportCycles

/-! # The scaled tangential balance and its period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem tangential_d (x : ℝ) :
    HasDerivAt p.tangential (p.a-p.slow.h*p.slow.K x*p.slow.F x) x := by
  apply (((p.orbit.dG _).comp x (p.arcAt_d x)).div_const p.A).congr_deriv
  simp only [p.orbit_force]
  change (p.a-p.c.k (p.arcAt x)*p.c.force (p.arcAt x))*p.A/p.A=
    p.a-p.A^2*(p.c.k (p.arcAt x)/p.A)*(p.c.force (p.arcAt x)/p.A)
  field_simp [p.Ap]
  simp only [mul_div_cancel_right₀ _ p.Ap.ne']

theorem tg_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.tangential u := by
  intro x
  have f (y : ℝ) : p.orbit.G y=p.a*p.c.tangentSupport y-p.b*p.c.normalSupport y := rfl
  rw [tangential,tangential,p.arc_shift,f,f,j.tangent _,j.normal _]

theorem h_eq : p.slow.h=p.H := p.A_sq

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.tangential_d
#print axioms ClosedSimilarity.Limits.Profile.tg_period
