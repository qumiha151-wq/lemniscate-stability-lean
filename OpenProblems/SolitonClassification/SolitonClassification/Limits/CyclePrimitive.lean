import SolitonClassification.Limits.CycleMean

/-! # The zero-based periodic primitive after subtraction of the mean -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def centered (f : Wave) (x : ℝ) := cumulative (atPhase f) x-x*avg f

theorem centered_d (f : Wave) (t : ℝ) :
    HasDerivAt (centered f) (atPhase f t-avg f) t :=
  (cumulative_d (at_c f) t).sub (hasDerivAt_mul_const _)

theorem centered_zero (f : Wave) : centered f 0=0 := by simp [centered,cumulative]

theorem centered_p (f : Wave) : Function.Periodic (centered f) cycle := by
  intro t
  have h := (at_p f).intervalIntegral_add_eq t 0
  rw [zero_add] at h
  have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((at_c f).intervalIntegrable (0:ℝ) t) ((at_c f).intervalIntegrable t (t+cycle))
  rw [h] at j
  rw [centered,centered,cumulative,←j,cumulative,add_mul,avg_eq,mul_div_cancel₀ _ cycle_pos.ne']
  ring

def prim (f : Wave) : Wave :=
  roll (centered f) (continuous_iff_continuousAt.mpr fun x => (centered_d f x).continuousAt)
    (centered_p f)

theorem prim_at (f : Wave) : atPhase (prim f)=centered f := funext fun x => roll_at x

theorem prim_d (f : Wave) (x : ℝ) :
    HasDerivAt (atPhase (prim f)) (atPhase f x-avg f) x := by
  rw [prim_at];exact centered_d f x

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.centered_p
#print axioms ClosedSimilarity.Limits.Branch.prim_d
