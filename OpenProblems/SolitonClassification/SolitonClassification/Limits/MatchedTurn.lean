import SolitonClassification.Limits.MatchedCurvature

/-! # Equality of the least support length and of the real signed return angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Fitted
variable {p : Profile} {g : p.slow.Chart} {r : ArcData} (a : Fitted g r)
include a

theorem period {v : ℝ} (b : p.Runs g v 1) : p.A*v=r.length := by
  have k := b.translate 0
  rw [Nat.cast_one,one_mul,zero_add,Motion.step] at k
  have j := a.arc p.slow.step
  rw [Motion.step,mul_div_cancel₀ _ p.slow.rate_pos.ne'] at j
  have i := r.clock_step 0
  rw [r.clock_zero,zero_add,zero_add] at i
  rw [k,i,p.arc_shift] at j
  linarith

theorem turn {v : ℝ} (b : p.Runs g v 1) : p.totalTurn v=r.turn := by
  let s := p.arcAt (g.time 0)
  have d (x : ℝ) : p.c.k x=r.k (x-s) := by rw [←a.shifted,sub_add_cancel]
  have j := r.k_step.intervalIntegral_add_eq (-s) 0
  rw [zero_add] at j
  have k := r.total 1
  rw [Nat.cast_one,one_mul,one_mul] at k
  rw [Profile.totalTurn,a.period b,show p.c.k=(fun x => r.k (x-s)) from funext d,
    intervalIntegral.integral_comp_sub_right,zero_sub,sub_eq_neg_add,j,k]

end Fitted

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Fitted.period
#print axioms ClosedSimilarity.Limits.Branch.Fitted.turn
