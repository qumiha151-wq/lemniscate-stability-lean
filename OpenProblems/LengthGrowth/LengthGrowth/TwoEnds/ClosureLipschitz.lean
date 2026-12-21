import LengthGrowth.TwoEnds.ClosureData

/-! # Quadratic difference estimate for the actual closure feedback -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace LinearSolve
variable (H₁ : LinearSolve a n R l m η C)

theorem feedback_difference (hl : l ∈ Icc 1 (2*R)) (hm : m ∈ Icc 1 (2*R)) (c : 0 ≤ C)
    (x y : Sources) :
    ‖H₁.feedback x - H₁.feedback y‖ ≤ 8*C^2 * R^2 * (‖x‖+‖y‖) * ‖x-y‖ := by
  rw [feedback,feedback,sub_sub_sub_cancel_left,norm_sub_rev]
  refine (error_lip a n hm.1 hl.1 _ _).trans ?_
  have j : l^2+m^2 ≤ 8*R^2 := by
    linarith only [pow_le_pow_left₀ (zero_le_one.trans hl.1) hl.2 2,
      pow_le_pow_left₀ (zero_le_one.trans hm.1) hm.2 2]
  rw [← map_sub]
  exact (mul_le_mul (mul_le_mul j (add_le_add (H₁.data_size x) (H₁.data_size y))
    (by positivity) (by positivity)) (H₁.data_size (x-y)) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)

theorem feedback_initial (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ‖H₁.feedback 0‖ = ‖deficit n m l (joinedCut a m l)‖ := by
  obtain ⟨_,_,s⟩ := sides h
  obtain ⟨P⟩ := s l hl
  obtain ⟨Q⟩ := s m hm
  rw [H₁.feedback_zero hl hm,Closing.initial n h hm hl P.diff Q.diff,neg_neg]

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.feedback_difference
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.feedback_initial
