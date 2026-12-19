import SolitonClassification.Limits.StressArgument
import SolitonClassification.Limits.ClosedPeriod

/-! # The continuous lift over a support period has exactly the physical turning -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem lap : p.SupportLap p.length := by
  have e : p.A*p.length=p.c.period := mul_div_cancel₀ _ p.Ap.ne'
  refine ⟨p.length_pos,?_,?_,?_,?_⟩
  · rw [e];exact p.c.periodic_k
  · rw [e];exact p.c.periodic_v
  · intro x
    rw [e]
    simp only [ClosedUnitFrenetCurve.normalSupport,p.c.periodic_x x,p.c.periodic_y x,
      p.c.periodic_tx x,p.c.periodic_ty x]
  intro x
  rw [e]
  simp only [ClosedUnitFrenetCurve.tangentSupport,p.c.periodic_x x,p.c.periodic_y x,
    p.c.periodic_tx x,p.c.periodic_ty x]

theorem v_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.slow.v u := by
  intro x
  rw [Motion.v,Motion.v,p.w_period j x]
  change (p.c.v (p.arcAt (x+u))/p.A^2)/_=_
  rw [p.arc_shift,j.v _];rfl

theorem heading_step {u : ℝ} (j : p.SupportLap u) (x : ℝ) :
    p.heading (x+u)=p.heading x+p.totalTurn u := by
  have k := j.k.intervalIntegral_add_eq (p.arcAt x) 0
  rw [zero_add,←cumulative_sub p.curvature_cont,←p.arc_shift] at k
  rw [heading,heading,p.v_period j x,totalTurn]
  linarith

theorem physical_step (x : ℝ) : p.heading (x+p.length)=p.heading x+p.rotation := by
  rw [p.heading_step p.lap,totalTurn,length,mul_div_cancel₀ _ p.Ap.ne',rotation]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.heading_step
#print axioms ClosedSimilarity.Limits.Profile.physical_step
