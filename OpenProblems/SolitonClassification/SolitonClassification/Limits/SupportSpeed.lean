import SolitonClassification.Limits.HighPhase
import SolitonClassification.Limits.TurnReturn

/-! # The phase speed repeats over every support lap -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem m_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.slow.m u := by
  intro x
  rw [Motion.m,Motion.m,Motion.r,Motion.r,p.w_period j x]
  change (p.c.k (p.arcAt (x+u))/p.A)/_=_
  rw [p.arc_shift,j.k _];rfl

theorem force_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.slow.F u := by
  intro x
  change p.c.force (p.arcAt (x+u))/p.A=p.c.force (p.arcAt x)/p.A
  rw [p.arc_shift,←p.c.positionForce_eq,p.law,p.law,
    j.normal _,j.tangent _]

theorem speed_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.slow.speed u := by
  intro x
  rw [p.slow.speed_eq,p.slow.speed_eq,p.w_period j x,p.m_period j x,p.force_period j x]

theorem repeat_phase {u : ℝ} (j : p.SupportLap u) (a : p.slow.Chart) (x t : ℝ) :
    a.time.symm (t+u)-a.time.symm t=a.time.symm (x+u)-a.time.symm x := by
  let f (t : ℝ) := a.time.symm (t+u)-a.time.symm t
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((a.derivative _).comp t ((hasDerivAt_id' t).add_const u)).sub (a.derivative t)).congr_deriv
    rw [p.speed_period j t,mul_one,sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) t x

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.repeat_phase
