import LengthGrowth.TwoEnds.TwoStrips

/-! # The pair of nonlinear length equations is contractive uniformly in the turning number -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)

def rates (x : Sources) : Speeds :=
  (D.Z.P.b + D.right.P.liftRate x,D.Z.Q.b + D.left.P.liftRate x)

theorem rates_zero : D.rates 0 = D.Z.input.2 := by
  rw [rates,D.right.lift_zero,D.left.lift_zero,add_zero,add_zero]
  rfl

theorem rates_size (x y : Sources) :
    ‖D.rates x-D.rates y‖ =
      max ‖D.right.P.liftRate x - D.right.P.liftRate y‖
        ‖D.left.P.liftRate x - D.left.P.liftRate y‖ := by
  simp only [rates,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_add_left_eq_sub]

theorem rates_small (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ {n : ℤ} {l m B : ℝ} (D : System a n R l m η C B),
      SmallMap R D.rates := by
  filter_upwards [speed_small h k c] with R e
  intro n l m B D
  refine ⟨by rw [D.rates_zero]; exact (D.Z.small D.input).2,fun x y hx hy => ?_⟩
  rw [D.rates_size]
  exact max_le ((e D.right rfl).lip x y hx hy) ((e D.left rfl).lip x y hx hy)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.rates_zero
#print axioms LengthGrowth.TwoEnds.Motion.System.rates_small
