import SolitonClassification.Ray.CycleResidual

/-! # One-sided energy inequalities near the straight state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Jet.Local

variable {z : Jet} {δ : ℝ} (l : Local z δ)
include l

theorem grow : 2*z.A - z.E/10^6 ≤ z.growth δ := by
  obtain ⟨a,b,c⟩ := l.linear (show z.u^2 ≤ 2*z.E by
    change z.A ≤ _
    linarith only [z.AE,z.E0])
  unfold growth perturb
  linarith only [z.E0,(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp c).1]

theorem damp : z.decay δ ≤ -z.Z + z.E/10^6 := by
  obtain ⟨i,j,k⟩ := z.deviations
  have q := mul_le_mul_of_nonneg_left z.ZE (by norm_num : (0:ℝ) ≤ 2)
  have a := (l.linear (i.trans q)).1
  have b := (l.linear (j.trans q)).2.1
  have c := (l.linear (k.trans q)).2.2
  unfold decay
  linarith only [z.E0,(abs_le.mp a).2,(abs_le.mp b).2,(abs_le.mp c).2]

theorem drag : z.drift δ ≤ z.E/10^6 := by
  have bound : |z.a*z.c| ≤ z.E := by
    rw [abs_le]
    constructor <;> linarith only [z.parts.1,z.parts.2.2,sq_nonneg (z.a-z.c),sq_nonneg (z.a+z.c)]
  have y := mul_le_mul l.d_small bound (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at y
  unfold drift h
  linarith only [z.E0,(abs_le.mp y).1,mul_nonneg l.slow0 (sq_nonneg z.d)]

end Jet.Local

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.grow
#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.damp
#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.drag
