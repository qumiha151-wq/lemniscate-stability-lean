import SolitonClassification.Mirror.LongExhaustion

/-! # Counting classes of images up to plane similarities and reflections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open ShapeMoments.Shooting

def similarityClass (p : Profile) := {S : Set ℂ | Related (range p.X) S}

def shapes (B δ : ℝ) (N M : ℕ) :=
  similarityClass '' {p | Eligible B δ N M p}

theorem class_eq (p q : Profile) : similarityClass p=similarityClass q ↔ Equivalent p q := by
  constructor
  · intro h
    have v : range q.X∈similarityClass q := Related.refl _
    rwa [←h] at v
  intro h
  ext S
  exact ⟨fun k => Related.trans (Related.symm h) k,fun k => Related.trans h k⟩

def Exhaustive (B δ : ℝ) (N M : ℕ) (p q r : Profile) :=
  ∀ u, Eligible B δ N M u → Equivalent p u ∨ Equivalent q u ∨ Equivalent r u

theorem Triple.exact {B δ ε : ℝ} {N M : ℕ} {p q r : Profile}
    (a : Triple B δ ε N M p q r) (e : Exhaustive B δ N M p q r) :
    shapes B δ N M={similarityClass p,similarityClass q,similarityClass r} ∧
    (shapes B δ N M).ncard=3 := by
  have w : shapes B δ N M={similarityClass p,similarityClass q,similarityClass r} := by
    ext S
    simp only [shapes,mem_image,mem_ofPred,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨u,k,rfl⟩
      rw [eq_comm (a:=similarityClass u),eq_comm (a:=similarityClass u),
        eq_comm (a:=similarityClass u),class_eq,class_eq,class_eq]
      exact e u k
    rintro (rfl|rfl|rfl)
    · exact ⟨p,a.first.toEligible,rfl⟩
    · exact ⟨q,a.second.toEligible,rfl⟩
    exact ⟨r,a.third.toEligible,rfl⟩
  obtain ⟨u,v,y⟩ := a.distinct
  exact ⟨w,Set.ncard_eq_three.mpr ⟨_,_,_,mt (class_eq p q).mp u,mt (class_eq p r).mp v,
    mt (class_eq q r).mp y,w⟩⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.class_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Triple.exact
