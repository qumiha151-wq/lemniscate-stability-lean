import LengthGrowth.TwoEnds.EquationSevenLinear

/-! # Nonlinear initial data on the same forcing variables as the evolution -/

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

def data : Sources →L[ℝ] Data := starts.comp (H₁.J 0)

def feedback (x : Sources) : Targets :=
  -constraints a n m l 0 - Closing.error a n m l (H₁.data x)

theorem data_size (x : Sources) : ‖H₁.data x‖ ≤ C * ‖x‖ :=
  (starts_bound _).trans (H₁.trace_bound _ _)

theorem feedback_zero (hl : 1 ≤ l) (hm : 1 ≤ m) :
    H₁.feedback 0 = -constraints a n m l 0 := by
  have e := error_size a n hm hl 0
  have p : Closing.error a n m l 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa using e) (norm_nonneg _))
  rw [feedback,map_zero,p,sub_zero]

theorem feedback_iff (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) (x : Sources) :
    H₁.feedback x = x.1.2 ↔ Matched n m l (Closing.actual a m l (H₁.data x)) := by
  obtain ⟨_,_,q⟩ := closure_derivative h
  obtain ⟨D,d,_,_,r,_⟩ := q m l hm hl n
  have e : D (H₁.data x) = x.1.2 := by
    rw [← d.fderiv]
    exact H₁.initial x
  rw [← closed_iff a n (zero_le_one.trans hm) (zero_le_one.trans hl),feedback,
    ← r,e]
  constructor
  · intro b
    rw [← sub_eq_zero] at b
    exact neg_eq_zero.mp ((show -constraints a n m l (H₁.data x) =
      -constraints a n m l 0 - (constraints a n m l (H₁.data x) -
        constraints a n m l 0 - x.1.2) - x.1.2 by abel).trans b)
  · intro b
    rw [b]
    abel

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.data_size
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.feedback_zero
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.feedback_iff
