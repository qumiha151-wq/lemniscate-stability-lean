import SolitonClassification.Counting.HalfResidue

/-! # Counting visits to a specified subset of the crossing set. -/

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

variable {p : Profile} {A : Set ℝ} {D : Set ℂ}

theorem restrict_bij (h : BijOn p.X A (selfPoints p)) (d : D ⊆ selfPoints p) :
    BijOn p.X (A ∩ p.X ⁻¹' D) D := by
  refine ⟨fun _ i => i.2,h.injOn.mono inter_subset_left,?_⟩
  intro z w
  obtain ⟨s,a,rfl⟩ := h.surjOn (d w)
  exact ⟨s,⟨a,w⟩,rfl⟩

theorem DoubleOnly.subtwice (h : DoubleOnly p) (f : (visits p).Finite)
    (d : D ⊆ selfPoints p) : (visits p ∩ p.X ⁻¹' D).ncard=2*D.ncard := by
  let A := side p (· < ·) ∩ p.X ⁻¹' D
  let B := side p (· > ·) ∩ p.X ⁻¹' D
  have u : visits p ∩ p.X ⁻¹' D=A∪B := by
    ext s
    constructor
    · rintro ⟨⟨t,z⟩,w⟩
      rcases z.2.2.1.lt_or_gt with a|a
      · exact Or.inl ⟨⟨t,z,a⟩,w⟩
      · exact Or.inr ⟨⟨t,z,a⟩,w⟩
    · rintro (⟨⟨t,z,_⟩,w⟩|⟨⟨t,z,_⟩,w⟩) <;> exact ⟨⟨t,z⟩,w⟩
  have e : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro s ⟨⟨t,w,i⟩,_⟩ ⟨⟨y,z,j⟩,_⟩
    obtain rfl := (h w).2 z
    exact i.not_ge j.le
  have w : (A∪B).Finite := u ▸ f.inter_of_left _
  have x : BijOn p.X A D := restrict_bij
    (h.select (· < ·) (fun a => a.lt_or_gt) (fun a => a.not_gt)) d
  have y : BijOn p.X B D := restrict_bij
    (h.select (· > ·) (fun a => a.lt_or_gt.symm) (fun a => a.not_gt)) d
  rw [u,ncard_union_eq e (w.subset subset_union_left) (w.subset subset_union_right),
    x.ncard_eq,y.ncard_eq,two_mul]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.DoubleOnly.subtwice
