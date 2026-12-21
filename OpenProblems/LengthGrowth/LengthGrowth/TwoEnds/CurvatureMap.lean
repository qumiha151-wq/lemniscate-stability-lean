import LengthGrowth.TwoEnds.NonlinearLoad

/-! # Uniform contraction of the full curvature map in the two real weighted spaces -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)

def sources (x : Sources) : Loads :=
  (D.Z.P.g + D.right.P.nonlinear x,-D.Z.Q.g + D.left.P.nonlinear x)

theorem sources_zero : D.sources 0 = D.Z.input.1.1 := by
  have e := gain_nonlinear D.front D.weight D.cost
  rw [sources,e.zero D.right,e.zero D.left,add_zero,add_zero]
  rfl

theorem sources_real (hx : ‖x‖ ≤ radius R) : RealPair (D.sources x) := by
  have e := gain_nonlinear D.front D.weight D.cost
  constructor
  · change Edge.realLoad (D.Z.P.g + D.right.P.nonlinear x) = _
    rw [map_add,D.Z.P.real,e.real D.right x hx]
    rfl
  · change Edge.realLoad (-D.Z.Q.g + D.left.P.nonlinear x) = _
    rw [map_add,map_neg,D.Z.Q.real,e.real D.left x hx]
    rfl

theorem sources_small (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ {n : ℤ} {l m B : ℝ} (D : System a n R l m η C B),
      SmallMap R D.sources := by
  filter_upwards [(gain_nonlinear h k c).small] with R e
  intro n l m B D
  refine ⟨by rw [D.sources_zero]; exact (D.Z.small D.input).1,fun x y hx hy => ?_⟩
  simp only [sources,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_add_left_eq_sub]
  exact max_le ((e D.right rfl).lip x y hx hy) ((e D.left rfl).lip x y hx hy)

theorem source_values (hx : ‖x‖ ≤ radius R) :
    Value D.right.len (D.sources x).1 (fun t s => exp (η*t) *
      (staticField a l t s + D.right.P.remainder x t s (D.right.P.jet x t s))) ∧
    Value D.left.len (D.sources x).2 (fun t s => -(exp (η*t) *
      (staticField a m t s + D.left.P.remainder x t s (D.left.P.jet x t s)))) := by
  have g {l : ℝ} (P : ArmInput a l η (B*radius R^2)) :
      Value (lengthAt l a.w) P.g (fun t s => exp (η*t)*staticField a l t s) := by
    filter_upwards [P.field] with t h
    filter_upwards [h] with s e _
    rw [e,weightedField,Complex.ofReal_re]
  constructor
  · refine ((g D.Z.P).add (D.right.nonlinear_value hx)).congr ?_
    intro t _ s _ _
    rw [show D.right.P.sign = 1 from rfl,one_mul,mul_add]
  · refine ((g D.Z.Q).neg.add (D.left.nonlinear_value hx)).congr ?_
    intro t _ s _ _
    rw [show D.left.P.sign = -1 from rfl,neg_one_mul,neg_mul,mul_add,neg_add]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.sources_small
#print axioms LengthGrowth.TwoEnds.Motion.System.source_values
