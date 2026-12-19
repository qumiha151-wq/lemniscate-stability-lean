import SolitonClassification.Limits.RadiusJump

/-! # Telescoping the variation and frame reversal along a finite chain -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem finite_steps (K : Finset ℝ) (h : c∈centers Y W) (k : d∈centers Y W)
    (l : c<d) (v : ∀ x∈Icc c d, 0<reach Y W x)
    (f : ∀ x, x∈K ↔ x∈Ioo c d ∧ x∈centers Y W) :
    axis W d=(-1:ℂ)^(K.card+1)*axis W c ∧
    variationOnFromTo (reach Y W) univ c d =
      D*(jump Y W c+∑ x∈K, jump Y W x) := by
  induction K using Finset.induction_on_min generalizing c with
  | empty =>
    have m (x : ℝ) (i : x∈Ioo c d) (j : x∈centers Y W) : False :=
      Finset.notMem_empty _ ((f x).mpr ⟨i,j⟩)
    obtain ⟨_,u,r⟩ := a.visit_step h k l m v
    simp only [Finset.card_empty,zero_add,pow_one,neg_mul,one_mul,Finset.sum_empty,add_zero,u,r]
    exact ⟨trivial,trivial⟩
  | insert x K g ih =>
    have i := (f x).mp (Finset.mem_insert_self _ _)
    have b : x∉K := fun j => (g _ j).false
    have m (y : ℝ) (j : y∈Ioo c x) (o : y∈centers Y W) : False := by
      have r := (f y).mpr ⟨⟨j.1,j.2.trans i.1.2⟩,o⟩
      have t := (Finset.mem_insert.mp r).resolve_left j.2.ne
      exact (g y t).not_ge j.2.le
    have n (y : ℝ) : y∈K ↔ y∈Ioo x d ∧ y∈centers Y W := by
      refine ⟨fun j => ?_,fun j => ?_⟩
      · have z := (f y).mp (Finset.mem_insert_of_mem j)
        exact ⟨⟨g y j,z.1.2⟩,z.2⟩
      exact (Finset.mem_insert.mp ((f y).mpr
        ⟨⟨i.1.1.trans j.1.1,j.1.2⟩,j.2⟩)).resolve_left j.1.1.ne'
    obtain ⟨_,r,e⟩ := a.visit_step h i.2 i.1.1 m
      (fun y j => v y ⟨j.1,j.2.trans i.1.2.le⟩)
    obtain ⟨u,p⟩ := ih i.2 i.1.2 (fun y j => v y ⟨i.1.1.le.trans j.1,j.2⟩) n
    rw [Finset.card_insert_of_notMem b,Finset.sum_insert b,u,r,pow_succ,
      ←variationOnFromTo.add (a.reach_lipschitz.locallyBoundedVariationOn univ)
        (mem_univ c) (mem_univ x) (mem_univ d),e,p]
    constructor <;> ring

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.finite_steps
