import SolitonClassification.Reflection.FiniteOverlap

/-! # Primitive expanders with identical turning and inflection count but finite image overlap -/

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

namespace Images
open ShapeMoments.Shooting

theorem distinct_twins {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ a b : ℝ, a∈Ioo (0:ℝ) 1 ∧ b∈Ioo (0:ℝ) 1 ∧ a≠b ∧ angle a=d ∧ angle b=d ∧
      ∀ B : ℝ, ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, ∃ p q : Profile,
        B<p.H ∧ B<q.H ∧ FirstReturn p j (turns d j) (copies d j) ∧
        FirstReturn q j (turns d j) (copies d j) ∧ ¬p.TwoRoots ∧ ¬q.TwoRoots ∧
        |p.minimumStress-a^2|<ε ∧ |q.minimumStress-b^2|<ε ∧
        p.minimumStress≠q.minimumStress ∧ ¬Related (range p.X) (range q.X) ∧
        ∀ (r : Bool) (c : ℂ), c≠0 → ∀ z : ℂ, (sim r c z '' range p.X ∩ range q.X).Finite := by
  obtain ⟨a,b,l,m,n,f,g,h⟩ := twins i
  refine ⟨a,b,l,m,n,f,g,fun B ε w => ?_⟩
  filter_upwards [h B ε w] with j v
  obtain ⟨p,q,h₁,h₂,p₀,q₀,p₁,q₁,k₁,k₂,d⟩ := v
  exact ⟨p,q,h₁,h₂,p₀,q₀,p₁,q₁,k₁,k₂,d,distinct d,fun r _ u z =>
    finite_intersection d r u z⟩

end Images

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.distinct_twins
