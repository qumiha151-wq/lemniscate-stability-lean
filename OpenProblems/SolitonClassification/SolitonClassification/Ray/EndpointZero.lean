import SolitonClassification.Ray.RectangleFaces

/-! # A common zero of the four shooting conditions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Rect

variable {L a m q c δ H : ℝ} {n : ℕ} (r : Rect L a m q c δ H n)

theorem solve : ∃ t : r.domain, ∀ i, i ≠ 0 → r.test t i = 0 := by
  classical
  let f : Controls → Controls := fun t => if h : t ∈ r.domain then r.test ⟨t,h⟩ else 0
  have e (t) (h : t ∈ r.domain) : f t = r.test ⟨t,h⟩ := dif_pos h
  have j := r.d.bench.shoot r.order (0 : Fin 4)
    (continuous_apply 0) (continuous_apply 1) (continuous_apply 2) (by
      intro t p
      obtain ⟨u,v,h,_⟩ := r.inside _ p
      exact ⟨u,v,r.d.large.trans h,r.d.late.trans_le h⟩)
    (fun _ _ d => d) (fun _ _ d => d) f (by
      intro i _
      rw [continuousOn_iff_continuous_domRestrict]
      exact (r.test_c i).congr (fun t => by
        change r.test t i = f t.val i
        rw [e _ t.property])) (by
      intro t p i b h
      rw [e _ p]
      exact ((r.tests ⟨t,p⟩ i b).1 h).le) (by
      intro t p i b h
      rw [e _ p]
      exact ((r.tests ⟨t,p⟩ i b).2 h).le)
  obtain ⟨t,h,k⟩ := j
  refine ⟨⟨t,h⟩,?_⟩
  rw [e t h] at k
  exact k

end Rect

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Rect.solve
