import SolitonClassification.Ray.ConditionalFaces

/-! # A two-stage shooting theorem with secondary data defined on a closed slice -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open Cube
variable {ι : Type} [Fintype ι] {a b : Space ι}

theorem slice_miranda (w : a≤b) (k : ι) {A B S : Set (Space ι)}
    (l : IsClosed A) (r : IsClosed B) (s : IsClosed S)
    (first : ∀ x∈Icc a b, x∈A∪B ∧ (x k=a k → x∈A) ∧ (x k=b k → x∈B))
    (cut : ∀ x∈Icc a b, x∈A∩B → x∈S)
    (F : Space ι → Space ι)
    (c : ∀ i, i≠k → ContinuousOn (fun x => F x i) S)
    (lower : ∀ x∈S, ∀ i, i≠k → x i=a i → F x i≤0)
    (upper : ∀ x∈S, ∀ i, i≠k → x i=b i → 0≤F x i) :
    ∃ x∈Icc a b, x∈S ∧ ∀ i, i≠k → F x i=0 := by
  classical
  let L (i : ι) := if i=k then A else {x | x∈S ∧ F x i≤0}
  let H (i : ι) := if i=k then B else {x | x∈S ∧ 0≤F x i}
  have u (i) : IsClosed (L i) := by
    unfold L
    split
    · exact l
    · exact s.isClosed_le (c i (by assumption)) continuousOn_const
  have v (i) : IsClosed (H i) := by
    unfold H
    split
    · exact r
    · exact s.isClosed_le continuousOn_const (c i (by assumption))
  have f (x) (z : x∈Icc a b) (h : x∈L k∩H k) : x∈S :=
    cut x z (by simpa only [L,H,if_pos rfl] using h)
  have g (x) (z : x∈Icc a b) (i) (j : i≠k → x∈L k∩H k) :
      x∈L i∪H i ∧ (x i=a i → x∈L i) ∧ (x i=b i → x∈H i) := by
    by_cases e : i=k
    · subst i
      simpa only [L,H,if_pos rfl] using first x z
    have t := f x z (j e)
    simp only [L,H,if_neg e,mem_union,mem_ofPred_eq]
    exact ⟨(le_total (F x i) 0).imp (fun p => ⟨t,p⟩) (fun p => ⟨t,p⟩),
      fun h => ⟨t,lower x t i e h⟩,fun h => ⟨t,upper x t i e h⟩⟩
  obtain ⟨x,z,t⟩ := two_stage w L H u v k g
  refine ⟨x,z,f x z (t k),fun i e => ?_⟩
  have h := t i
  simp only [L,H,if_neg e,mem_inter_iff,mem_ofPred_eq] at h
  exact le_antisymm h.1.2 h.2.2

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.slice_miranda
