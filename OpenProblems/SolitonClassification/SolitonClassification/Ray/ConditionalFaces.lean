import SolitonClassification.Ray.ClosedFaceDistance

/-! # Ordered face conditions specified by closed sets only on the relevant slice -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open Cube
variable {ι : Type} [Fintype ι] {a b : Space ι}

theorem closed_miranda (w : a≤b) (L H : ι → Set (Space ι))
    (c : ∀ i, IsClosed (L i)) (d : ∀ i, IsClosed (H i)) (rank : ι → ℕ)
    (p : ∀ x∈Icc a b, ∀ i, (∀ j, rank j<rank i → x∈L j∩H j) →
      x∈L i∪H i ∧ (x i=a i → x∈L i) ∧ (x i=b i → x∈H i)) :
    ∃ x∈Icc a b, ∀ i, x∈L i∩H i := by
  let F (x : Space ι) (i : ι) := Face.signed (L i) (H i) x
  have f : Continuous F := continuous_pi fun i => Face.continuous _ _
  obtain ⟨x,u,v⟩ := projected_zero w f.continuousOn
  refine ⟨x,u,fun i => ?_⟩
  induction i using (measure rank).wf.induction with
  | h i prior =>
    obtain ⟨m,r,s⟩ := p x u i prior
    exact Face.both (c i) (d i) m
      (v i (fun t => Face.left (c i) _ (r t)) (fun t => Face.right _ (d i) (s t)))

theorem two_stage (w : a≤b) (L H : ι → Set (Space ι))
    (c : ∀ i, IsClosed (L i)) (d : ∀ i, IsClosed (H i)) (k : ι)
    (p : ∀ x∈Icc a b, ∀ i, (i≠k → x∈L k∩H k) →
      x∈L i∪H i ∧ (x i=a i → x∈L i) ∧ (x i=b i → x∈H i)) :
    ∃ x∈Icc a b, ∀ i, x∈L i∩H i := by
  classical
  apply closed_miranda w L H c d (fun i => if i=k then 0 else 1)
  exact fun x v i h => p x v i (fun n => h k (by simp [n]))

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.closed_miranda
#print axioms ClosedSimilarity.Limits.Ray.two_stage
