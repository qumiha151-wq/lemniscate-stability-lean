import SolitonClassification.Limits.Counting

/-! # Local summability without a positive lower bound for the radii -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem sum_radii (l : s≤t) :
    Summable (fun x : meeting Y W s t => amplitude W x) ∧
    ∑' x : meeting Y W s t, amplitude W x ≤ γ*((t-s+4*halfTime)/2) := by
  have b : 0 ≤ (fun x : meeting Y W s t => amplitude W x) := fun x => (amp x.2.1).le
  have k (K : Finset (meeting Y W s t)) :
      ∑ x∈K, amplitude W x ≤ γ*((t-s+4*halfTime)/2) := by
    let e := Function.Embedding.subtype (fun x => x∈meeting Y W s t)
    have m (x) (j : x∈K.map e) : x∈meeting Y W s t := by
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp j
      exact y.2
    have h := a.sum_durations l (K.map e) m
    rw [Finset.sum_map] at h
    unfold amplitude
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ γ_pos.le
    change 2*(∑ x∈K, halfSpan W x) ≤ _ at h
    linarith
  exact ⟨summable_of_sum_le b k,Real.tsum_le_of_sum_le b k⟩

theorem meeting_countable (l : s≤t) : (meeting Y W s t).Countable := by
  have k := (a.sum_radii l).1.countable_support.image Subtype.val
  apply Set.Countable.mono _ k
  intro x hx
  exact ⟨⟨x,hx⟩,(amp hx.1).ne',rfl⟩

theorem centers_countable : (centers Y W).Countable := by
  have h := Set.countable_iUnion (fun n : ℕ => a.meeting_countable
    (show -(n:ℝ)≤n by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  apply Set.Countable.mono _ h
  intro x hx
  obtain ⟨n,h⟩ := exists_nat_gt |x|
  obtain ⟨i,j⟩ := abs_lt.mp h
  exact mem_iUnion.mpr ⟨n,hx,(i.trans (inside hx).2).le,((inside hx).1.trans j).le⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.sum_radii
#print axioms ClosedSimilarity.Limits.Chain.meeting_countable
#print axioms ClosedSimilarity.Limits.Chain.centers_countable
