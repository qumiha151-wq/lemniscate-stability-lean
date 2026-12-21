import LengthGrowth.TwoEnds.ProfileIntegral

/-! # The cumulative true energy error vanishes on the expanding interval -/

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

theorem Evolution.observed_cont (e : D.Evolution x) (ht : 0 < t) :
    Continuous (D.observed x t) :=
  continuous_iff_continuousAt.mpr fun s => (e.observed_deriv D ht s).continuousAt

theorem Trajectory.energy_error (h : D.Trajectory x Z) (ht : 0 < t) :
    ‖D.energyOffset x t - D.profileOffset x t‖ ≤
      (D.data x).width t * exp (-η*t) * ((2*peak a.k+1)/100) := by
  have c : Continuous (fun s => D.observed x t s ^2-1) :=
    ((h.toEvolution.observed_cont D ht).pow 2).sub continuous_const
  have q : Continuous (fun s => a.k s^2-1) := ((cont_k a).pow 2).sub continuous_const
  have w := (h.toEvolution.fixed_interval D).positive t
  rw [D.width_eq] at w
  have p : -(D.span x t).2 ≤ (D.span x t).1 := by linarith
  rw [energyOffset,profileOffset,← intervalIntegral.integral_sub
    (c.intervalIntegrable _ _) (q.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := exp (-η*t)/100*(2*peak a.k+1)) ?_).trans_eq ?_
  · intro s hs
    rw [uIoc_of_le p] at hs
    rw [Real.norm_eq_abs,sub_sub_sub_cancel_right]
    exact h.square_error D ht.le (Ioc_subset_Icc_self hs)
  rw [sub_neg_eq_add,abs_of_pos w,D.width_eq]
  ring

theorem Trajectory.energy_constant (h : D.Trajectory x Z) :
    Tendsto (D.energyOffset x) atTop (𝓝 (2*bendOffset a)) := by
  have k := (D.width_decay x 1).mul_const ((2*peak a.k+1)/100)
  simp only [pow_one,zero_mul] at k
  have v : Tendsto (fun t => D.energyOffset x t - D.profileOffset x t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0:ℝ)).mono (fun _ ht => h.energy_error D ht)) k
  have q := v.add (D.profile_limit x)
  simpa only [sub_add_cancel,zero_add] using q

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.energy_constant
