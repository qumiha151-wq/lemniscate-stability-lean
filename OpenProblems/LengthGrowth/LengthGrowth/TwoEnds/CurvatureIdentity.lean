import LengthGrowth.TwoEnds.ArmCoefficients

/-! # The exact first equation before estimating any of its higher derivatives -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

open Differential

theorem physical_eq (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2)
    (hs : s ∈ Icc 0 (lengthAt l a.w t)) {j : Fin 5 → ℝ}
    (v : P.low x 0 t s = j 0) (w : P.low x 1 t s = j 1) :
    P.physical x t s j =
      Quarter.B (truncated a (lengthAt l a.w t)) s + P.lin x t s j + P.remainder x t s j := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have a₀ := (mixed_truncated h (hl.trans (length_min hw l t))).1
  let K := truncated a (lengthAt l a.w t)
  have J : generator (K s) (deriv K s) (deriv (deriv K) s) (iteratedDeriv 4 K s)
      (Quarter.G K s) = Quarter.B K s := by
    simp only [generator,Quarter.B,iteratedDeriv_succ,iteratedDeriv_zero]
  have g : P.full x t s = Quarter.G K s + P.first x t s + P.rest x t s := by
    rw [P.split h hl x ht hb hs,anchoredG,a₀,zero_mul,add_zero,variation,← add_assoc]
  dsimp only [physical]
  rw [g,Differential.factorization, J,P.isolated hl hw x t hs.1]
  simp only [remainder,product,coefficient,v,w]
  rfl

theorem equation (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2)
    (hs : s ∈ Icc 0 (lengthAt l a.w t)) {j : Fin 5 → ℝ}
    (v : P.low x 0 t s = j 0) (w : P.low x 1 t s = j 1) (q : ℝ) :
    q - P.lin x t s j = staticField a l t s + P.remainder x t s j ↔
      q + motion a (lengthAt l a.w t) s = P.physical x t s j := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  rw [P.physical_eq h hl x ht hb hs v w,staticField,Cut.remainder,
    anchoredB_agrees (mixed_truncated h (hl.trans (length_min hw l t))).1]
  constructor <;> intro e <;> linarith only [e]

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.physical_eq
#print axioms LengthGrowth.TwoEnds.Motion.Wing.equation
