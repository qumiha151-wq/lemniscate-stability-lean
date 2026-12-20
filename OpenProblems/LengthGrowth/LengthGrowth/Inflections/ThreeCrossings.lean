import LengthGrowth.Inflections.StableQuarter

/-! # Existence of a rotating profile with exactly three simple zeros -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

theorem three_simple :
    ∃ a : Profile, Matching.Front a ∧ Clear a ∧
      ∃ s : ℝ, s ∈ Ioo (0:ℝ) 48 ∧ a.p 0 < 0 ∧ 0 < a.p s ∧ 0 < a.p (-s) ∧
        ∀ x, a.k x = 0 ↔ x = -s ∨ x = 0 ∨ x = s := by
  obtain ⟨a,d,h⟩ := clear_profile
  obtain ⟨s,i,j,p,r⟩ := h.half_line d.origin.1
  refine ⟨a,d,h,s,⟨i,j⟩,by linarith [d.slope.2],p,by rw [(d.parity s).2.1]; exact p,?_⟩
  intro x
  rcases le_total 0 x with k|k
  · rw [r x k]
    simp [show x ≠ -s by linarith]
  have m := r (-x) (neg_nonneg.mpr k)
  rw [(d.parity x).1,neg_eq_zero,neg_eq_zero,neg_eq_iff_eq_neg] at m
  rw [m]
  simp [show x ≠ s by linarith, or_comm]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.three_simple
