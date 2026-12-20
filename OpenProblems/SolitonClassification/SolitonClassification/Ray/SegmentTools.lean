import SolitonClassification.Ray.SmallSeeds

/-! # First contact for a scalar barrier and a displacement estimate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem fence {f : ℝ → ℝ} {a b B : ℝ} (c : ContinuousOn f (Icc a b))
    (start : f a < B)
    (step : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, f s ≤ B) → f t < B) :
    ∀ t ∈ Icc a b, f t < B := by
  by_contra! h
  let K := Icc a b ∩ {s | f s = B}
  obtain ⟨r,u,v⟩ := h
  have ne : K.Nonempty := by
    obtain ⟨s,l,w⟩ := intermediate_value_Icc u.1
      (c.mono (Icc_subset_Icc_right u.2)) (show B ∈ Icc (f a) (f r) from ⟨start.le,v⟩)
    exact ⟨s,⟨l.1,l.2.trans u.2⟩,w⟩
  have compact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := B))) inter_subset_left
  obtain ⟨t,⟨i,j⟩,m⟩ := compact.exists_isMinOn ne continuousOn_id
  apply (step t i ?_).ne (show f t = B from j)
  intro s l
  by_contra! high
  obtain ⟨y,p,d⟩ := intermediate_value_Icc l.1
    (c.mono (Icc_subset_Icc_right (l.2.trans i.2))) (show B ∈ Icc (f a) (f s) from ⟨start.le,high.le⟩)
  have z : t ≤ y := m (show y ∈ K from ⟨⟨p.1,p.2.trans (l.2.trans i.2)⟩,d⟩)
  have e := le_antisymm p.2 (l.2.trans z)
  exact high.ne (e ▸ d.symm)

theorem travel {f : ℝ → ℝ} {a b C : ℝ} (p : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ C) :
    |f b - f a| ≤ C*(b-a) := by
  apply abs_le.mpr
  constructor
  · have i := rises (f := fun t => f t + C*t) p (by
      intro t ht
      obtain ⟨v,d,k⟩ := h t ht
      exact ⟨_,d.add ((hasDerivAt_id' t).const_mul C),by linarith only [(abs_le.mp k).1]⟩)
    linarith only [i]
  · have i := falls (f := fun t => f t - C*t) p (by
      intro t ht
      obtain ⟨v,d,k⟩ := h t ht
      exact ⟨_,d.sub ((hasDerivAt_id' t).const_mul C),by linarith only [(abs_le.mp k).2]⟩)
    linarith only [i]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.fence
#print axioms ClosedSimilarity.Limits.Ray.travel
