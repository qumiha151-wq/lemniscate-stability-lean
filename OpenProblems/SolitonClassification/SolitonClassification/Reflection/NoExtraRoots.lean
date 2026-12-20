import SolitonClassification.Reflection.TrackingLevels

/-! # Compact exclusion away from all limiting roots -/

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

theorem exclude {S : Set ℝ} (k : IsCompact S) (i : S⊆Ioo (0:ℝ) 1)
    {d : ℝ} {T : ℕ → ℝ} (l : Tendsto T atTop (𝓝 d))
    {p : ℕ → ℝ → Prop}
    (h : ∀ x∈S, angle x=d → ∀ᶠ v in near x, Series.scaled v.1 v.2=T v.1 → p v.1 v.2) :
    ∀ᶠ j in atTop, ∀ t∈S, Series.scaled j t=T j → p j t := by
  apply compact_tail k
  intro x m
  by_cases b : angle x=d
  · exact h x m b
  have r := (series (i m)).2.2.together
  have w := (r.sub (l.comp tendsto_fst)).eventually_ne (sub_ne_zero.mpr b)
  filter_upwards [w] with v g f
  exact (sub_ne_zero.mp g f).elim

theorem half_turn_only :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 target) ∧
      (∀ᶠ j in atTop, angleOf j (u j)=π) ∧
      ∀ S : Set ℝ, IsCompact S → S⊆Ioo (0:ℝ) 1 →
        ∀ᶠ j in atTop, ∀ t∈S, angleOf j t=π ↔ t=u j := by
  obtain ⟨u,v,y,z⟩ := track target_bounds target_simple.1 target_simple.2.ne
    (tendsto_const_nhds (x:=0))
  have h : ∀ᶠ j in atTop, angleOf j (u j)=π := by
    filter_upwards [y,eventually_gt_atTop 0] with j e n
    simpa only [mul_zero,add_zero] using (scaled_iff n 0 _).mp e
  refine ⟨u,v,h,fun S k i => ?_⟩
  have a := exclude k i (tendsto_const_nhds (x:=0)) (p:=fun j t => t=u j) (by
    intro t m e
    rw [(zero_iff (i m)).mp e]
    exact z)
  filter_upwards [h,a,eventually_gt_atTop 0] with j r f n t m
  refine ⟨fun e => f t m ?_,fun b => b.symm ▸ r⟩
  rw [scaled_iff n,e,mul_zero,add_zero]

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.exclude
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.half_turn_only
