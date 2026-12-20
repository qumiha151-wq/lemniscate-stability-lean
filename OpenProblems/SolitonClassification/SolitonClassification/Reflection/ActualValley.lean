import SolitonClassification.Reflection.SingleValley

/-! # The minimum is also simple for the unscaled support turn -/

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

theorem affine_turn {j : ℕ} (h : 0<j) :
    angleOf j=fun t => π+π/(j:ℝ)^2*Series.scaled j t := by
  funext t
  rw [Series.scaled]
  have w : 0<(j:ℝ) := by exact_mod_cast h
  field_simp
  ring

theorem actual {j : ℕ} {l r c : ℝ} (v : Valley (Series.scaled j) l r c) (h : 0<j) :
    Valley (angleOf j) l r c := by
  have w : 0<π/(j:ℝ)^2 := by positivity
  have e : deriv (angleOf j)=fun t => π/(j:ℝ)^2*deriv (Series.scaled j) t := by
    funext t;rw [affine_turn h,deriv_const_add,deriv_const_mul_field]
  refine ⟨v.inside,?_,?_,?_,fun t a k => ?_,fun t a k => ?_⟩
  · rw [affine_turn h]
    exact continuousOn_const.add (continuousOn_const.mul v.continuous)
  · simp only [e,v.critical,mul_zero]
  · rw [e,deriv_const_mul_field]
    exact mul_pos w v.simple
  · rw [e];exact mul_neg_of_pos_of_neg w (v.left t a k)
  rw [e];exact mul_pos w (v.right t a k)

theorem actual_turns :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 center) ∧
      Tendsto (fun j => Series.scaled j (u j)) atTop (𝓝 bottom) ∧
      ∀ l r, 0<l → r<1 → center∈Ioo l r → ∀ᶠ j in atTop,
        Valley (Series.scaled j) l r (u j) ∧ Valley (angleOf j) l r (u j) := by
  obtain ⟨u,v,z⟩ := critical_roots
  refine ⟨u,v,critical_values v,fun l r p b i => ?_⟩
  filter_upwards [normalized p b i v z,eventually_gt_atTop 0] with j s h
  exact ⟨s,actual s h⟩

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.actual_turns
