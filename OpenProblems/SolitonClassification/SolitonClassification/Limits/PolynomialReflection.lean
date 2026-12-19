import SolitonClassification.Limits.PolynomialCycle

/-! # The integrated nonlinear system preserves the reflection subspace -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem normal_rev (z : Box) : normal (rev z)=reflect (normal z) := by
  simp [normal,rev,reflected_mul,reflected_pow,reflect_m,reflect_v]

theorem slow_rev (z : Box) : slowTime (rev z)=reflect (slowTime z) := rfl

theorem spin_rev (z : Box) : spinRate (rev z)=reflect (spinRate z) := by
  rw [spinRate,normal_rev,slow_rev,spinRate]
  simp only [rev,reflected_mul,reflected_pow,reflect_m]

theorem rates_rev (z : Box) :
    xRate (rev z)=reflect (xRate z) ∧ yRate (rev z)= -reflect (yRate z) ∧
    uRate (rev z)= -reflect (uRate z) ∧ correction (rev z)=reflect (correction z) := by
  simp only [xRate,yRate,uRate,correction,spin_rev,slow_rev,normal_rev]
  simp [rev,reflected_mul,reflected_pow,reflect_m,reflect_v]
  abel

theorem update_rev (z : Box) : update (rev z)=rev (update z) := by
  obtain ⟨a,b,c,d⟩ := rates_rev z
  simp only [update,a,b,c,d,map_neg,invert_reflect,neg_neg]
  rfl

theorem residual_rev (e y : ℝ) (z : Box) :
    residual ((e,y),rev z)=rev (residual ((e,y),z)) := by
  simp only [residual,update_rev]
  simp [rev,base,reflect_one]
  abel

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.rates_rev
#print axioms ClosedSimilarity.Limits.Branch.residual_rev
