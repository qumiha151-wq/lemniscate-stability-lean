import LengthGrowth.TwoEnds.ArmPath

/-! # Uniform spatial bounds and differences for the signed paths -/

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


namespace Wing

variable (P : Wing l w η C)

theorem low_le (hl : 1 ≤ l) (hw : 0 ≤ w) (x : Sources) (i : Fin 2) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (lengthAt l w t)) :
    |P.low x i t s| ≤ exp (-η*t) * (2 * (C * ‖x‖)) := by
  rw [low,abs_mul,abs_mul,P.unit,one_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (((P.on hl hw x ht).point
    (hl.trans (length_min hw l t)) i hs).trans
      (mul_le_mul_of_nonneg_left (P.path_le x t) (by norm_num))) (exp_pos _).le

theorem low_sub (x y : Sources) (i : Fin 2) (t : ℝ) (hs : 0 ≤ s) :
    P.low (x-y) i t s = P.low x i t s - P.low y i t s := by
  rw [low,map_sub,row_sub _ _ _ hs,mul_sub]
  rfl

theorem low_diff (hl : 1 ≤ l) (hw : 0 ≤ w) (x y : Sources) (i : Fin 2) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (lengthAt l w t)) :
    |P.low x i t s - P.low y i t s| ≤ exp (-η*t) * (2 * (C * ‖x-y‖)) := by
  rw [← P.low_sub x y i t hs.1]
  exact P.low_le hl hw _ _ ht hs

theorem low_zero (hl : 1 ≤ l) (hw : 0 ≤ w) (i : Fin 2) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (lengthAt l w t)) : P.low 0 i t s = 0 := by
  have h := P.low_le hl hw 0 i ht hs
  simpa using h

theorem move_diff (k : 0 < η) (x y : Sources) (t : ℝ) :
    |P.move x t - P.move y t| ≤ (sqrt η)⁻¹ * (C * ‖x-y‖) := by
  rw [← P.move_sub k]
  exact P.move_le k _ _

theorem move_zero (k : 0 < η) (t : ℝ) : P.move 0 t = 0 := by
  simpa using P.move_le k 0 t

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.low_le
#print axioms LengthGrowth.TwoEnds.Motion.Wing.low_diff
#print axioms LengthGrowth.TwoEnds.Motion.Wing.move_diff
