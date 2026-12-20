import SolitonClassification.Reflection.NoExtraRoots

/-! # The two tracked roots exhaust the compact part of the branch for every converging interior target -/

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

theorem two_only {d : ℝ} (b : d∈Ioo bottom edge) {T : ℕ → ℝ} (l : Tendsto T atTop (𝓝 d)) :
    ∃ (x y : ℝ) (u v : ℕ → ℝ), x≠y ∧ angle x=d ∧ angle y=d ∧
      Tracking u x T ∧ Tracking v y T ∧
      (∀ᶠ j in atTop, u j≠v j ∧ 0<deriv (Series.scaled j) (u j) ∧
        deriv (Series.scaled j) (v j)<0) ∧
      ∀ S : Set ℝ, IsCompact S → S⊆Ioo (0:ℝ) 1 →
        ∀ᶠ j in atTop, ∀ t∈S,
          angleOf j t=π+π/(j:ℝ)^2*T j ↔ t=u j ∨ t=v j := by
  obtain ⟨x,y,n,p,q,h⟩ := exactly_two b
  obtain ⟨i,e⟩ := (h x).mpr (.inl rfl)
  obtain ⟨k,f⟩ := (h y).mpr (.inr rfl)
  obtain ⟨u,r⟩ := track i e p.ne' l
  obtain ⟨v,w⟩ := track k f q.ne l
  refine ⟨x,y,u,v,n,e,f,r,w,?_,fun S c g => ?_⟩
  · have a : Tendsto (fun j => (j,u j)) atTop (near x) := tendsto_id.prodMk r.1
    have d : Tendsto (fun j => (j,v j)) atTop (near y) := tendsto_id.prodMk w.1
    filter_upwards [(r.1.sub w.1).eventually_ne (sub_ne_zero.mpr n),
      a.eventually ((series i).2.2.diff.together.eventually (lt_mem_nhds p)),
      d.eventually ((series k).2.2.diff.together.eventually (gt_mem_nhds q))]
      with j s α β
    exact ⟨sub_ne_zero.mp s,α,β⟩
  have a := exclude c g l (p:=fun j t => t=u j ∨ t=v j) (by
    intro t m e
    rcases (h t).mp ⟨g m,e⟩ with rfl|rfl
    · exact r.2.2.mono fun _ o b => Or.inl (o b)
    exact w.2.2.mono fun _ o b => Or.inr (o b))
  filter_upwards [a,r.2.1,w.2.1,eventually_gt_atTop 0] with j o b₁ b₂ k t m
  rw [←scaled_iff k]
  exact ⟨o t m,fun e => e.elim (fun a => a.symm ▸ b₁) (fun a => a.symm ▸ b₂)⟩

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.two_only
