import LengthGrowth.TwoEnds.BaseSources

/-! # Solve the frozen evolution with the true forcing errors and exact nonlinear closure -/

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

variable (U : LinearSolve a n R l m η C) (Z : Base a n l m η A)

def WithBase (x : Sources) : Prop :=
  U.Fixed (fun _ => Z.input.1.1) (fun _ => Z.input.2) x

theorem with_base (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (u : Prepared U) (e : A ≤ radius R/2) :
    ∃! x, WithBase U Z x :=
  U.solve h hl hm u.small (SmallMap.constant (Z.small e).1) (SmallMap.constant (Z.small e).2)

theorem fixed_size {F : Sources → Loads} {G : Sources → Speeds}
    (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) (u : Prepared U)
    (b : SmallMap R F) (d : SmallMap R G) (e : U.Fixed F G x) :
    ‖x‖ ≤ 2 * ‖((F 0,-constraints a n m l 0),G 0)‖ := by
  have r := ((b.pair u.small).pair d).lip x 0 e.1 (by rw [norm_zero]; exact (radius_pos R).le)
  have p := ((U.fixed_iff h hl hm _).mp e).2
  rw [p,U.feedback_zero hl hm,sub_zero] at r
  have q := norm_le_norm_sub_add x ((F 0,-constraints a n m l 0),G 0)
  linarith only [q,r]

theorem base_size (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (u : Prepared U) (e : A ≤ radius R/2) (f : WithBase U Z x) : ‖x‖ ≤ 2*A :=
  (fixed_size U h hl hm u (SmallMap.constant (Z.small e).1) (SmallMap.constant
    (Z.small e).2) f).trans (mul_le_mul_of_nonneg_left Z.size (by norm_num))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.with_base
#print axioms LengthGrowth.TwoEnds.Motion.fixed_size
#print axioms LengthGrowth.TwoEnds.Motion.base_size
