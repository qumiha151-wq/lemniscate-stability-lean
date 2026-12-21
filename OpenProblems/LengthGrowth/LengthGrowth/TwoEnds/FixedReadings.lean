import LengthGrowth.TwoEnds.UniformReference

/-! # Invert a small change of forcing with the two initial readings held fixed -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {P Q : Loads → PairFields → Prop}

namespace Constrained
variable (R₁ : Constrained a n l m η C P) (T : PairFields →L[ℝ] Loads)

def sourceOnly := R₁.S.comp (ContinuousLinearMap.inl ℝ Loads Targets)

theorem sourceOnly_bound (c : 0 ≤ C) : ‖R₁.sourceOnly‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ c
  intro g
  change ‖R₁.S (g,0)‖ ≤ _
  simpa only [norm_zero,zero_div,add_zero] using (R₁.bound g 0).norm

theorem split (g : Loads) (h : Targets) :
    R₁.S (g,h) = R₁.sourceOnly g + R₁.S (0,h) := by
  change _ = R₁.S (g,0) + R₁.S (0,h)
  rw [← map_add]
  simp

theorem fixed_input (c : 0 ≤ C) (b : ‖T‖ * C ≤ 1/2) :
    ∃ G : JointInput →L[ℝ] Loads, ∀ g h, G (g,h) - T (R₁.S (G (g,h),h)) = g := by
  have p : ‖-(T.comp R₁.sourceOnly)‖ ≤ 1/2 := by
    rw [norm_neg]
    exact (T.opNorm_comp_le R₁.sourceOnly).trans
      ((mul_le_mul_of_nonneg_left (R₁.sourceOnly_bound c) (norm_nonneg _)).trans b)
  obtain ⟨U,_,e⟩ := invert_half _ p
  let D := T.comp (R₁.S.comp (ContinuousLinearMap.inr ℝ Loads Targets))
  let F := (ContinuousLinearMap.id ℝ Loads).coprod D
  refine ⟨U.comp F,fun g h => ?_⟩
  let k := U (F (g,h))
  have r : k - T (R₁.sourceOnly k) = g + T (R₁.S (0,h)) := by
    rw [sub_eq_add_neg]
    exact e (F (g,h))
  change k - T (R₁.S (k,h)) = g
  rw [R₁.split,map_add,← sub_sub,r,add_sub_cancel_right]

end Constrained
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.Constrained.sourceOnly_bound
#print axioms LengthGrowth.TwoEnds.Closing.Constrained.fixed_input
