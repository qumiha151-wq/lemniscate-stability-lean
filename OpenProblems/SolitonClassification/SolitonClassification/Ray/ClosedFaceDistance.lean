import SolitonClassification.Ray.OrderedMiranda

/-! # A continuous test for membership in a closed face, including the empty set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Face
variable {X : Type} [MetricSpace X]

open scoped Classical in
def away (S : Set X) (x : X) := if S.Nonempty then Metric.infDist x S else (1:ℝ)

theorem distance (S : Set X) : Continuous (away S) := by
  unfold away
  by_cases h : S.Nonempty
  · simp only [if_pos h]
    exact (Metric.lipschitz_infDist_pt S).continuous
  · simp only [if_neg h]
    exact continuous_const

theorem nonnegative (S : Set X) (x : X) : 0≤away S x := by
  rw [away]
  split
  · exact Metric.infDist_nonneg
  · exact zero_le_one

theorem test {S : Set X} (h : IsClosed S) (x : X) : away S x=0 ↔ x∈S := by
  by_cases r : S.Nonempty
  · rw [away,if_pos r,h.mem_iff_infDist_zero r]
  · rw [away,if_neg r]
    exact iff_of_false one_ne_zero (fun k => r ⟨x,k⟩)

def signed (L H : Set X) (x : X) := away L x-away H x

theorem continuous (L H : Set X) : Continuous (signed L H) := (distance L).sub (distance H)

theorem left {L : Set X} (a : IsClosed L) (H : Set X) {x : X} (p : x∈L) : signed L H x≤0 :=
  sub_nonpos.mpr (((test a _).mpr p).trans_le (nonnegative _ _))

theorem right (L : Set X) {H : Set X} (a : IsClosed H) {x : X} (p : x∈H) : 0≤signed L H x :=
  sub_nonneg.mpr (((test a _).mpr p).trans_le (nonnegative _ _))

theorem both {L H : Set X} (a : IsClosed L) (b : IsClosed H) {x : X}
    (k : x∈L ∪ H) (v : signed L H x=0) : x∈L ∩ H := by
  have r := sub_eq_zero.mp v
  rcases k with p|p
  · exact ⟨p,(test b _).mp (r.symm.trans ((test a _).mpr p))⟩
  · exact ⟨(test a _).mp (r.trans ((test b _).mpr p)),p⟩

end Face

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Face.both
#print axioms ClosedSimilarity.Limits.Ray.Face.distance
