import SolitonClassification.Counting.GeometricPoints

/-! # Each ordering selects one preimage of every double point. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

def side (p : Profile) (r : ℝ → ℝ → Prop) :=
  {s | ∃ t, Collision p s t ∧ r s t}

variable {p : Profile} (h : DoubleOnly p)
include h

theorem DoubleOnly.select (r : ℝ → ℝ → Prop)
    (a : ∀ {s t}, s≠t → r s t ∨ r t s) (b : ∀ {s t}, r s t → ¬ r t s) :
    BijOn p.X (side p r) (selfPoints p) := by
  refine ⟨?_,?_,?_⟩
  · rintro s ⟨_,w,_⟩
    exact w.point
  · rintro s ⟨t,w,i⟩ u ⟨v,f,j⟩ e
    by_contra g
    have z : Collision p s u := ⟨w.1,f.1,g,e⟩
    obtain rfl := (h w).2 z
    obtain rfl := (h f).2 z.symm
    exact b i j
  · rintro _ ⟨s,⟨t,w⟩,rfl⟩
    rcases a w.2.2.1 with i|i
    · exact ⟨s,⟨t,w,i⟩,rfl⟩
    · exact ⟨t,⟨s,w.symm,i⟩,w.2.2.2.symm⟩

theorem DoubleOnly.twice (f : (visits p).Finite) :
    (visits p).ncard=2*(selfPoints p).ncard := by
  have eq : visits p=side p (· < ·) ∪ side p (· > ·) := by
    ext s
    constructor
    · rintro ⟨t,z⟩
      rcases z.2.2.1.lt_or_gt with a|a
      · exact Or.inl ⟨t,z,a⟩
      · exact Or.inr ⟨t,z,a⟩
    · rintro (⟨t,z,_⟩|⟨t,z,_⟩) <;> exact ⟨t,z⟩
  have e : Disjoint (side p (· < ·)) (side p (· > ·)) := by
    apply Set.disjoint_left.mpr
    rintro s ⟨t,w,i⟩ ⟨u,z,j⟩
    obtain rfl := (h w).2 z
    exact i.not_ge j.le
  rw [eq] at f ⊢
  rw [ncard_union_eq e (f.subset subset_union_left) (f.subset subset_union_right),
    (h.select (· < ·) (fun a => a.lt_or_gt) (fun a => a.not_gt)).ncard_eq,
    (h.select (· > ·) (fun a => a.lt_or_gt.symm) (fun a => a.not_gt)).ncard_eq,two_mul]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.DoubleOnly.twice
