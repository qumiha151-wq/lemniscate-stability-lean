import SolitonClassification.Limits.AdjointDerivatives

/-! # Construct the second correction one periodic coefficient at a time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem integral_add (f g : Wave) : integral (f+g)=integral f+integral g := by
  simp only [integral,map_add,add_smul,smul_add,smul_sub];abel

theorem integral_scale (c : ℝ) (f : Wave) : integral (c • f)=c • integral f := by
  simp only [integral,map_smul,smul_eq_mul,mul_smul,←smul_sub]
  rw [smul_comm]

namespace Quad
variable (q : Quad)

def correction : Quad :=
  ⟨-integral q.base,-integral q.xx,-integral q.xy,-integral q.yy⟩

theorem correction_mean : q.correction.centered := by
  simp [centered,correction,integral_mean]

theorem correction_val (x y : ℝ) :
    q.correction.val x y= -integral (q.val x y) := by
  simp only [correction,val,integral_add,integral_scale,smul_neg];abel

theorem correction_dx (x y : ℝ) :
    q.correction.dx x y= -integral (q.dx x y) := by
  simp only [correction,dx,integral_add,integral_scale,smul_neg];abel

theorem correction_dy (x y : ℝ) :
    q.correction.dy x y= -integral (q.dy x y) := by
  simp only [correction,dy,integral_add,integral_scale,smul_neg];abel

theorem correction_diff (h : q.centered) (x y : ℝ) :
    Diff (q.correction.val x y) (-q.val x y) := by
  rw [correction_val]
  exact (integral_diff (q.means h x y).1).neg

end Quad

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Quad.correction_diff
#print axioms ClosedSimilarity.Limits.Selected.Quad.correction_mean
