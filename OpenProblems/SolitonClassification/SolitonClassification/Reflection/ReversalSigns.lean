import SolitonClassification.Reflection.ReflectedArc

/-! # Reversibility of the complete phase equations at a crest -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem rev_L (x y : ℝ) : reflect (L (-x) y)=L x y := by
  rw [L,map_add,map_smul,map_smul,reflect_v,reflect_u,neg_smul,smul_neg,neg_neg,L]

theorem rev_W (x y : ℝ) : reflect (W (-x) y)= -W x y := by
  rw [W,reflected_mul,reflect_v,rev_L,W,neg_mul]

theorem rev_R (x y : ℝ) : reflect (R (-x) y)=R x y := by
  rw [R,reflected_mul,reflect_u,rev_L,R]

theorem rev_X (x y : ℝ) : reflect (X₁ (-x) y)=X₁ x y := by
  rw [X₁,map_add,map_sub,reflect_u,map_smul,rev_R,map_smul,rev_W,
    neg_div,neg_smul,smul_neg,neg_neg,X₁]

theorem rev_Y (x y : ℝ) : reflect (X₂ (-x) y)= -X₂ x y := by
  rw [X₂,map_add,map_add,map_neg,reflect_v,map_smul,rev_R,map_smul,rev_W,
    neg_smul,smul_neg,X₂]
  abel

theorem rev_fast (x y : ℝ) : reflect (fast (-x) y)=fast x y := by
  rw [fast,map_smul,reflected_mul,reflect_U,rev_L,fast]

theorem rev_angle (x y : ℝ) : reflect (B₂ (-x) y)=B₂ x y := by
  rw [B₂,map_smul,rev_R,B₂]

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rev_X
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rev_Y
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rev_fast
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rev_angle
