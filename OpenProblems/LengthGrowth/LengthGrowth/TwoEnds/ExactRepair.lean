import LengthGrowth.TwoEnds.SolveReadings
import LengthGrowth.Inflections.TwoEndCount

/-! # Correcting the right circular tail while keeping the entire left half fixed -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

open Corrector

variable {D C B N : ℝ} {w v : ℝ → ℝ}

variable {A : ℝ} {T : ℝ × ℝ → ℝ → ℝ}

def FixedSize (u : ℝ → ℝ) (L B : ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ Inside L u ∧ ∀ x, ∀ j : ℕ, j ≤ 4 → |iteratedDeriv j u x| ≤ B

theorem solve_deficit (m : 1 ≤ M) (l : 1 ≤ L)
    (p : 0 < A) (h : ControlPair L A (truncated a L) T)
    (d : ‖deficit n M L (joinedCut a M L)‖ ≤ radius A/L) :
    ∃ u : ℝ → ℝ, FixedSize u L (2*A*‖deficit n M L (joinedCut a M L)‖*L⁻¹) ∧
      Matched n M L (joinedCut a M L + u) := by
  let F := joinedCut a M L
  have i := zero_lt_one.trans_le l
  obtain ⟨y,e,r⟩ := h.inverse l (truncated_cont a L) p d
  refine ⟨T y,⟨h.smooth y,h.inside y,?_⟩,?_⟩
  · intro x j t
    apply (h.jets y x j t).trans
    apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr i).le
    linarith only [mul_le_mul_of_nonneg_left e p.le]
  have g : EqOn (F+T y) F (Icc (-M) 0) := by
    intro x j
    rw [Pi.add_apply,(h.inside y x (Or.inl (by linarith [j.2]))).eq_of_nhds,Pi.zero_apply,add_zero]
  have v : EqOn (F+T y) (truncated a L + T y) (Icc 0 L) :=
    fun _ j => congrArg (·+_) (right_cut a M L j)
  rw [exact_iff,deficit,required_congr (zero_le_one.trans m) g,readings_congr i.le v,r]
  rw [deficit,readings_congr i.le (right_cut a M L),add_sub_cancel,sub_self]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.solve_deficit
