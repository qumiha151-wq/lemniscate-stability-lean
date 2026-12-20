import SolitonClassification.Limits.PeriodPrimitive

/-! # Integration by parts with the unique zero-mean phase primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def integral (f : Wave) := (√2:ℝ) • (invert f-avg (invert f) • (1:Wave))

theorem integral_mean (f : Wave) : avg (integral f)=0 := by
  rw [integral,map_smul,map_sub,avg_const,sub_self,smul_zero]

theorem integral_diff {f : Wave} (i : avg f=0) : Diff (integral f) f := by
  intro t
  change HasDerivAt (fun z => √2*(atPhase (invert f) z-avg (invert f)*1)) _ t
  rw [invert_at]
  have d := centered_d f t
  rw [i,sub_zero] at d
  exact (d.sub_const _).const_mul _

theorem integral_reflect (f : Wave) : reflect (integral f)= -integral (reflect f) := by
  rw [integral,integral,map_smul,map_sub,reflect_const,invert_reflect,map_neg,avg_reflect,
    neg_smul,neg_sub_neg,←smul_neg,neg_sub]

theorem integral_neg (f : Wave) : integral (-f)= -integral f := by
  rw [integral,integral,map_neg,map_neg,neg_smul,neg_sub_neg,←smul_neg,neg_sub]

theorem correction_parts {x a f : Wave} (p : Diff x a) (z : avg f=0) :
    avg (a*(-integral f))=avg (x*f) := by
  rw [mul_neg,map_neg,p.parts (integral_diff z)]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.integral_diff
#print axioms ClosedSimilarity.Limits.Selected.integral_reflect
#print axioms ClosedSimilarity.Limits.Selected.correction_parts
