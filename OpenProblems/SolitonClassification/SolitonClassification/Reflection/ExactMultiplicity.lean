import SolitonClassification.Reflection.TwoIntervals

/-! # An exact multiplicity formula for every real target at finite index -/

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

def roots (f : ℝ → ℝ) (I : Set ℝ) (d : ℝ) := {t | t∈I ∧ f t=d}

theorem simple_count {f : ℝ → ℝ} {I : Set ℝ} (h : InjOn f I) {W : Set ℝ} (v : f '' I=W)
    (d : ℝ) [Decidable (d∈W)] :
    (roots f I d).Finite ∧ (roots f I d).ncard=if d∈W then 1 else 0 := by
  split
  · rename_i b
    rw [←v] at b
    obtain ⟨t,k,rfl⟩ := b
    have e : roots f I (f t)={t} := by
      ext y
      exact ⟨fun w => h w.1 k w.2,fun w => (mem_singleton_iff.mp w).symm ▸ ⟨k,rfl⟩⟩
    rw [e]
    exact ⟨finite_singleton _,ncard_singleton _⟩
  rename_i b
  have e : roots f I d=∅ := Set.eq_empty_iff_forall_notMem.mpr fun t k =>
    b (v ▸ (show d∈f '' I from ⟨t,k.1,k.2⟩))
  rw [e]
  exact ⟨finite_empty,ncard_empty _⟩

def count (lo left right d : ℝ) : ℕ :=
  (if d∈Icc lo left then 1 else 0)+(if d∈Ioc lo right then 1 else 0)

theorem Valley.counting {f : ℝ → ℝ} {l r c : ℝ} (v : Valley f l r c) (d : ℝ) :
    (roots f (Icc l r) d).Finite ∧
    (roots f (Icc l r) d).ncard=count (f c) (f l) (f r) d := by
  obtain ⟨p,h⟩ := simple_count v.falling.injOn v.left_values d
  obtain ⟨q,k⟩ := simple_count (v.rising.injOn.mono Ioc_subset_Icc_self) v.right_values d
  have m : roots f (Icc l r) d=roots f (Icc l c) d∪roots f (Ioc c r) d := by
    ext t
    simp only [roots,mem_ofPred_eq,mem_union,mem_Ioc,mem_Icc]
    have := v.inside.1
    have := v.inside.2
    grind
  have b : Disjoint (roots f (Icc l c) d) (roots f (Ioc c r) d) :=
    Set.disjoint_left.mpr fun _ x y => y.1.1.not_ge x.1.2
  rw [m,ncard_union_eq b p q,h,k]
  exact ⟨p.union q,rfl⟩

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.Valley.counting
