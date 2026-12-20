import SolitonClassification.Reflection.ActualValley

/-! # The ranges on the two sides of a nondegenerate minimum, including endpoint values -/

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

namespace Fold
open Series

namespace Valley
variable {f : ℝ → ℝ} {l r c : ℝ} (v : Valley f l r c)
include v

theorem falling : StrictAntiOn f (Icc l c) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (v.continuous.mono (Icc_subset_Icc_right v.inside.2.le)) ?_
  rw [interior_Icc]
  exact fun t h => v.left t ⟨h.1.le,(h.2.trans v.inside.2).le⟩ h.2

theorem rising : StrictMonoOn f (Icc c r) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (v.continuous.mono (Icc_subset_Icc_left v.inside.1.le)) ?_
  rw [interior_Icc]
  exact fun t h => v.right t ⟨(v.inside.1.trans h.1).le,h.2.le⟩ h.1

theorem only_critical {t : ℝ} (h : t∈Icc l r) : deriv f t=0 ↔ t=c := by
  rcases lt_trichotomy t c with b|rfl|b
  · exact iff_of_false (v.left t h b).ne b.ne
  · exact iff_of_true v.critical rfl
  exact iff_of_false (v.right t h b).ne' b.ne'

theorem left_values : f '' Icc l c=Icc (f c) (f l) := by
  have h := v.inside.1.le
  apply Subset.antisymm _ (intermediate_value_Icc' h
    (v.continuous.mono (Icc_subset_Icc_right v.inside.2.le)))
  rintro _ ⟨t,b,rfl⟩
  exact ⟨v.falling.antitoneOn b (right_mem_Icc.mpr h) b.2,
    v.falling.antitoneOn (left_mem_Icc.mpr h) b b.1⟩

theorem right_values : f '' Ioc c r=Ioc (f c) (f r) := by
  have h := v.inside.2.le
  ext d
  constructor
  · rintro ⟨t,b,rfl⟩
    have g := Ioc_subset_Icc_self b
    exact ⟨v.rising (left_mem_Icc.mpr h) g b.1,v.rising.monotoneOn g (right_mem_Icc.mpr h) b.2⟩
  intro b
  obtain ⟨t,k,e⟩ := intermediate_value_Icc h
    (v.continuous.mono (Icc_subset_Icc_left v.inside.1.le)) (Ioc_subset_Icc_self b)
  exact ⟨t,⟨(v.rising.lt_iff_lt (left_mem_Icc.mpr h) k).mp (b.1.trans_eq e.symm),k.2⟩,e⟩

end Valley

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.Valley.left_values
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.Valley.right_values
