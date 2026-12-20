import SolitonClassification.Reflection.IntrinsicMinimum

/-! # Different stress ratios force finite intersection after every plane similarity -/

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

theorem finite_intersection {p q : Profile} (h : p.minimumStress≠q.minimumStress)
    (j : Bool) {c : ℂ} (u : c≠0) (d : ℂ) :
    (sim j c d '' range p.X ∩ range q.X).Finite := by
  rw [←Set.range_comp]
  apply Set.not_infinite.mp
  intro k
  have a : Regular p.X 1 := regular (marked p)
  have b : Regular q.X 1 := regular (marked q)
  have w := a.transformed j u d
  have v : Function.Periodic (sim j c d ∘ p.X) p.c.period :=
    fun t => congrArg (sim j c d) (periodic p t)
  obtain ⟨x,r,e,l⟩ := infinite_overlap w b v (periodic q) p.c.period_pos q.c.period_pos k
  have i : r≠0 := abs_pos.mp (e.symm ▸ div_pos b.pos w.pos)
  apply distinct h
  exact ⟨j,c,d,u,by rw [←Set.range_comp];exact (same_range i l).symm⟩

end Images

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Images.finite_intersection
