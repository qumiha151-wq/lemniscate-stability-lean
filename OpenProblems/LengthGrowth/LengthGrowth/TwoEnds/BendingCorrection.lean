import LengthGrowth.TwoEnds.MaterialBending

/-! # The energy correction equals the signed integral on exactly the moving arclength interval -/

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

variable {Z : ℝ → ℝ → ℝ}

theorem measure_eq (x : Sources) (t : ℝ) (f : ℝ → ℝ) :
    (∫ s in -(D.span x t).2..(D.span x t).1, f s) =
      (D.data x).width t * ∫ z in (0:ℝ)..1, f (D.point x t z) := by
  have q := Neumann.signed_integral (D.span x t).1 (D.span x t).2 1 f
  rw [mul_one,add_sub_cancel_right,intervalIntegral.integral_const_mul] at q
  simp only [point,(D.frame_span x t).1,(D.frame_span x t).2,D.width_eq]
  exact q.symm

theorem Evolution.point_index (e : D.Evolution x) (t z : ℝ) :
    D.arcIndex x t (D.point x t z) = z := by
  rw [arcIndex,point,(D.frame_span x t).1,sub_add_cancel]
  exact mul_div_cancel_left₀ z ((e.fixed_interval D).positive t).ne'

theorem Evolution.offset_eq (e : D.Evolution x) (t : ℝ) :
    D.energyOffset x t =
      (D.data x).width t * (∫ z in (0:ℝ)..1, D.V x t z ^2) - (D.data x).width t := by
  have c : Continuous (fun z => D.V x t z ^2) := ((e.contV D).uncurry_left t).pow 2
  have p : EqOn (fun z => D.observed x t (D.point x t z)^2 - 1)
      (fun z => D.V x t z ^2 - 1) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro z hz
    dsimp only
    have j := e.point_index D t z
    rw [D.observed_eq x t _ (j.symm ▸ hz : D.arcIndex x t (D.point x t z) ∈ Icc (0:ℝ) 1),j]
  rw [energyOffset,D.measure_eq,intervalIntegral.integral_congr p,
    intervalIntegral.integral_sub (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,mul_sub,mul_one]

theorem Trajectory.bending_eq (h : D.Trajectory x Z) (ht : 0 ≤ t) :
    loopScale t * Inflections.bending ((D.data x).mkappa Z t) ((D.data x).mv Z t) -
      (D.data x).width (loopClock t) = D.energyOffset x (loopClock t) := by
  rw [h.material.bending _ ht,h.toEvolution.offset_eq D (loopClock t)]
  rfl

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.bending_eq
