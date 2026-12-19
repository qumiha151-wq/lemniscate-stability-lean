import SolitonClassification.Limits.SolveAverage

/-! # The signed angular increment and normalized traversal time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def angle (e : ℝ) (z : Box) := e*(cycle*avg (spinRate z))
def duration (e : ℝ) (z : Box) := e*(cycle*avg (slowTime z))

theorem angle_analytic {z : ℝ → Box} (a : AnalyticAt ℝ z 0) :
    AnalyticAt ℝ (fun e => angle e (z e)) 0 := by
  have := spin_cd
  have := a.contDiffAt (n:=ω)
  unfold angle
  apply ContDiffAt.analyticAt
  fun_prop

theorem duration_analytic {z : ℝ → Box} (a : AnalyticAt ℝ z 0) :
    AnalyticAt ℝ (fun e => duration e (z e)) 0 := by
  have := time_cd
  have := a.contDiffAt (n:=ω)
  unfold duration
  apply ContDiffAt.analyticAt
  fun_prop

theorem angle_d {q : ℝ} {z : ℝ → Box} (a : AnalyticAt ℝ z 0) (i : z 0=base q) :
    HasDerivAt (fun e => angle e (z e)) (cycle*(-q/3)) 0 := by
  have m := (avg.contDiff.comp spin_cd).differentiable (by norm_num) (z 0)
  have k := (m.comp 0 a.differentiableAt).hasDerivAt.const_mul cycle
  apply ((hasDerivAt_id' (0:ℝ)).mul k).congr_deriv
  simp only [Function.comp_apply,i,avg_spin,one_mul,zero_mul,add_zero]

theorem duration_d {q : ℝ} {z : ℝ → Box} (a : AnalyticAt ℝ z 0) (i : z 0=base q) :
    HasDerivAt (fun e => duration e (z e)) cycle 0 := by
  have m := (avg.contDiff.comp time_cd).differentiable (by norm_num) (z 0)
  have k := (m.comp 0 a.differentiableAt).hasDerivAt.const_mul cycle
  apply ((hasDerivAt_id' (0:ℝ)).mul k).congr_deriv
  simp only [Function.comp_apply,i,avg_time,one_mul,mul_one,zero_mul,add_zero]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.angle_d
#print axioms ClosedSimilarity.Limits.Branch.duration_d
