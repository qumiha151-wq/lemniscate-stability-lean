import SolitonClassification.Mirror.CurvatureMirrors

/-! # Exactly two symmetry centers on the half-open support interval -/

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

variable (p : Journey)

theorem centers (b : p.Primitive) {s : ℝ} : EvenAt p.k s ↔
    (∃ m : ℤ, s=m*p.length) ∨ (∃ m : ℤ, s=p.length/2+m*p.length) := by
  rw [even_iff,periods_iff _ b]
  constructor
  · rintro ⟨m,y⟩
    rcases Int.even_or_odd m with ⟨r,rfl⟩|⟨r,rfl⟩
    · left;refine ⟨r,?_⟩;push_cast at y;linarith
    right;refine ⟨r,?_⟩;push_cast at y;linarith
  rintro (⟨m,rfl⟩|⟨m,rfl⟩)
  · exact ⟨2*m,by push_cast;ring⟩
  exact ⟨2*m+1,by push_cast;ring⟩

theorem two_centers (b : p.Primitive) :
    (Ico 0 p.length ∩ {s | EvenAt p.k s})=({0,p.length/2}:Set ℝ) := by
  have h := p.length_pos
  ext s
  simp only [mem_inter_iff,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,mem_Ico]
  rw [even_iff,periods_iff _ b]
  constructor
  · rintro ⟨⟨i,j⟩,m,y⟩
    have u : 0≤m := by
      exact_mod_cast nonneg_of_mul_nonneg_left (show 0≤(m:ℝ)*p.length by linarith) h
    have v : m<2 := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (show (m:ℝ)*p.length<2*p.length by linarith) h.le
    interval_cases m <;> norm_num at y <;> first | left;linarith | right;linarith
  rintro (rfl|rfl)
  · exact ⟨⟨le_rfl,h⟩,0,by simp⟩
  exact ⟨⟨by linarith,by linarith⟩,1,by push_cast;ring⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.centers
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.two_centers
