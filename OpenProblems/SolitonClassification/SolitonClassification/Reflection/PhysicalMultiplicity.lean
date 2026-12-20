import SolitonClassification.Reflection.ExactMultiplicity

/-! # Exact parameter counts in a compact family, including rational closure -/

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

structure Counts (j : ℕ) (l r c : ℝ) : Prop where
  raw : Valley (angleOf j) l r c
  normalized : Valley (Series.scaled j) l r c
  exact : ∀ t∈Icc l r, Smooth j t ∧ Exact (branch j t) j
  closed : ∀ t∈Icc l r, ∀ {m n : ℕ} (h : RationalTurn (angleOf j t) m n),
    FirstReturn ((branch j t).realize h) j m n
  number : ∀ α : ℝ, (roots (angleOf j) (Icc l r) α).Finite ∧
    (roots (angleOf j) (Icc l r) α).ncard=
      count (angleOf j c) (angleOf j l) (angleOf j r) α

theorem complete :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 center) ∧
      Tendsto (fun j => Series.scaled j (u j)) atTop (𝓝 bottom) ∧
      ∀ l r, 0<l → r<1 → center∈Ioo l r → ∀ᶠ j in atTop, Counts j l r (u j) := by
  obtain ⟨u,v,k,h⟩ := actual_turns
  refine ⟨u,v,k,fun l r p b i => ?_⟩
  have w := on_interval p b
  filter_upwards [h l r p b i,w.physical,w.first] with j e y a
  exact ⟨e.2,e.1,fun t m => ⟨(y t m).1,(y t m).2.1⟩,a,e.2.counting⟩

theorem at_most_two {K : Set ℝ} (k : IsCompact K) (i : K⊆Ioo (0:ℝ) 1) :
    ∀ᶠ j in atTop, ∀ α, (roots (angleOf j) K α).Finite ∧
      (roots (angleOf j) K α).ncard≤2 := by
  obtain ⟨u,_,_,h⟩ := complete
  let S := insert center K
  have v : S.Nonempty := ⟨center,mem_insert _ _⟩
  have w : S⊆Ioo (0:ℝ) 1 := insert_subset center_bounds i
  obtain ⟨l,b,p⟩ := (k.insert center).exists_isLeast v
  obtain ⟨r,t,q⟩ := (k.insert center).exists_isGreatest v
  obtain ⟨x,y,z⟩ := exists_between (w b).1
  obtain ⟨a,d,e⟩ := exists_between (w t).2
  have sub : S⊆Ioo x a := fun _ m => ⟨z.trans_le (p m),lt_of_le_of_lt (q m) d⟩
  filter_upwards [h x a y e (sub (mem_insert _ _))] with j g α
  have f : roots (angleOf j) K α⊆roots (angleOf j) (Icc x a) α :=
    fun _ m => ⟨Ioo_subset_Icc_self (sub (mem_insert_of_mem _ m.1)),m.2⟩
  obtain ⟨l₁,l₂⟩ := g.number α
  refine ⟨l₁.subset f,(ncard_le_ncard f l₁).trans ?_⟩
  rw [l₂,count];split <;> split <;> decide

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.complete
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.at_most_two
