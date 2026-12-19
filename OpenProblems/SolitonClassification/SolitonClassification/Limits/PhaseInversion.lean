import SolitonClassification.Limits.CycleInverse

/-! # Reflection commutes with averaging and reverses the primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def reflect : Wave →L[ℝ] Wave :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun t => -t,continuous_neg⟩

theorem reflect_at (f : Wave) (t : ℝ) :
    atPhase (reflect f) t=atPhase f (-t) := by
  change f (-(t:AddCircle cycle))=f ((-t:ℝ):AddCircle cycle)
  rw [AddCircle.coe_neg]

theorem reflect_const (c : ℝ) : reflect (c • (1:Wave))=c • (1:Wave) := rfl

theorem avg_reflect (f : Wave) : avg (reflect f)=avg f := by
  rw [avg_eq,avg_eq]
  simp only [reflect_at,intervalIntegral.integral_comp_neg,neg_zero]
  have i := (at_p f).intervalIntegral_add_eq (-cycle) 0
  rw [neg_add_cancel,zero_add] at i
  rw [i]

theorem invert_reflect (f : Wave) : invert (reflect f)= -reflect (invert f) := by
  apply wave_ext
  intro x
  change atPhase (invert (reflect f)) x= -atPhase (reflect (invert f)) x
  rw [reflect_at,invert_at,invert_at,centered,centered,avg_reflect,cumulative,cumulative]
  simp only [reflect_at,intervalIntegral.integral_comp_neg,neg_zero]
  rw [intervalIntegral.integral_symm]
  ring

theorem odd_zero {f : Wave} (h : reflect f= -f) : avg f=0 := by
  have j := avg_reflect f
  rw [h,map_neg] at j
  linarith

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.avg_reflect
#print axioms ClosedSimilarity.Limits.Branch.invert_reflect
#print axioms ClosedSimilarity.Limits.Branch.odd_zero
