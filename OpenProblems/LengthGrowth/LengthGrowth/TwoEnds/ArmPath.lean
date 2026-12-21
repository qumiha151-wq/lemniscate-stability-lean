import LengthGrowth.TwoEnds.SignedArms

/-! # Physical low rows, endpoint values and motion of a signed arm -/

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

def low (x : Sources) (i : Fin 2) (t s : ℝ) :=
  P.sign * exp (-η*t) * row (P.path t x) i s

def move (x : Sources) (t : ℝ) := Motion.position η (P.rate x) t

set_option maxHeartbeats 95000 in
theorem on (hl : 1 ≤ l) (hw : 0 ≤ w) (x : Sources) (ht : 0 ≤ t) :
    OnArm (lengthAt l w t) (P.path t x) :=
  all_rows (p := fun t => P.path t x) (P.domain x) (P.follows x) hl hw ht

theorem low_joint (x : Sources) (i : Fin 2) :
    Continuous (Function.uncurry (P.low x i)) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
    (row_joint (p := fun t => P.path t x) (P.follows x).1 i)

theorem low_cont (x : Sources) (i : Fin 2) (t : ℝ) : Continuous (P.low x i t) :=
  (P.low_joint x i).comp (continuous_const.prodMk continuous_id')

theorem right (hl : 1 ≤ l) (hw : 0 ≤ w) (x : Sources) (ht : 0 ≤ t) :
    P.low x 1 t (lengthAt l w t) = 0 := by
  rw [low,(P.on hl hw x ht).2,mul_zero]

theorem derivative (hl : 1 ≤ l) (hw : 0 ≤ w) (x : Sources) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (lengthAt l w t)) :
    HasDerivWithinAt (P.low x 0 t) (P.low x 1 t s) (Icc 0 (lengthAt l w t)) s :=
  ((P.on hl hw x ht).deriv hs).const_mul (P.sign * exp (-η*t))

theorem center (x : Sources) (t : ℝ) :
    P.low x 0 t 0 = P.sign * exp (-η*t) * (tag (P.path t x)).re := by
  rw [low,row_center]

theorem move_cont (k : 0 < η) (x : Sources) : Continuous (P.move x) :=
  position_cont k _

theorem move_sub (k : 0 < η) (x y : Sources) (t : ℝ) :
    P.move (x-y) t = P.move x t - P.move y t := by
  simp only [move,map_sub,← integrate_apply k,map_sub,BoundedContinuousFunction.sub_apply]

theorem move_le (k : 0 < η) (x : Sources) (t : ℝ) :
    |P.move x t| ≤ (sqrt η)⁻¹ * (C * ‖x‖) := by
  rw [← Real.norm_eq_abs]
  exact (position_bound k _ _).trans (mul_le_mul_of_nonneg_left (P.rate_le x) (by positivity))

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.low_joint
#print axioms LengthGrowth.TwoEnds.Motion.Wing.derivative
#print axioms LengthGrowth.TwoEnds.Motion.Wing.move_le
