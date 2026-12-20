import SolitonClassification.Limits.TiltDerivative

/-! # Resolve the two possible orientations at the marked maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

def Signed (Y W : ℝ → ℂ) (σ : ℝ) := (σ=1 ∨ σ= -1) ∧
  Y 0= -(σ:ℂ)*Complex.I*(ratio Y:ℂ)*companion W 0

include e

theorem live (s : ℝ) : 0<‖W s‖ := (e.2.2.2.2.2.2 s).1

theorem signed : ∃ σ, Signed Y W σ := by
  let B := ratio Y • companion W 0
  have v : ‖B‖=‖Y 0‖ := by
    rw [show B=ratio Y • companion W 0 from rfl,norm_smul,Real.norm_of_nonneg e.ratio_bounds.1.le,
      e.2.2.1]
    exact div_mul_cancel₀ _ D_pos.ne'
  have u : inner ℝ B (Y 0)=0 := by
    rw [show B=ratio Y • companion W 0 from rfl,real_inner_smul_left,e.2.2.2.1,mul_zero]
  have i : B≠0 := norm_pos_iff.mp (v.trans_gt e.1)
  rcases right_angle_units i u v.symm with k|k
  · refine ⟨-1,.inr rfl,?_⟩
    unfold B at k
    rw [Complex.real_smul] at k
    rw [k,Complex.ofReal_neg,Complex.ofReal_one];ring
  refine ⟨1,.inl rfl,?_⟩
  unfold B at k
  rw [Complex.real_smul] at k
  rw [k,Complex.ofReal_one];ring

theorem initial : companion W 0=(D:ℂ)*axis W 0 := by
  have v : radius W 0=1 := by rw [e.weight,angle_self];simp [ovalWeight]
  rw [companion_axis (e.live _),v,mul_one];rfl

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.live
#print axioms ClosedSimilarity.Limits.Ellipse.signed
#print axioms ClosedSimilarity.Limits.Ellipse.initial
