import LengthGrowth.TwoEnds.SpanDecay

/-! # The two unequal ends contribute the same finite profile correction -/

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

def profileOffset (x : Sources) (t : ℝ) :=
  ∫ s in -(D.span x t).2..(D.span x t).1, (a.k s)^2-1

def energyOffset (x : Sources) (t : ℝ) :=
  ∫ s in -(D.span x t).2..(D.span x t).1, (D.observed x t s)^2-1

theorem profile_limit (x : Sources) :
    Tendsto (D.profileOffset x) atTop (𝓝 (2*bendOffset a)) := by
  let g := fun s => (a.k s)^2-1
  have h : IntegrableOn g (Ioi (0:ℝ)) := Integrals.integrable D.right.front
  have c : Continuous g := ((cont_k a).pow 2).sub continuous_const
  obtain ⟨p,q⟩ := D.span_top x
  rw [two_mul]
  refine ((intervalIntegral_tendsto_integral_Ioi 0 h q).add
    (intervalIntegral_tendsto_integral_Ioi 0 h p)).congr ?_
  intro t
  have e (s) : g s = g (-s) := by simp [g,(D.right.front.parity s).1]
  have v : (∫ s in (0:ℝ)..(D.span x t).2, g s) =
      ∫ s in -(D.span x t).2..0, g s := by
    rw [intervalIntegral.integral_congr (g := fun s => g (-s)) (fun s _ => e s),
      intervalIntegral.integral_comp_neg,neg_zero]
  rw [v]
  exact intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _)

theorem Trajectory.square_error (h : D.Trajectory x Z) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    |D.observed x t s ^2 - a.k s^2| ≤ exp (-η*t)/100 * (2*peak a.k+1) := by
  have e := h.toEvolution.observed_near D h.accurate ht hs
  have k := Integrals.peak_le D.right.front s
  have p : exp (-η*t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.weight.le) ht)
  rw [show D.observed x t s ^2 - a.k s^2 =
    (D.observed x t s - a.k s)*(D.observed x t s + a.k s) by ring,abs_mul]
  have v : |D.observed x t s + a.k s| ≤ 2*peak a.k+1 := by
    rw [abs_le] at k e ⊢
    constructor <;> linarith
  exact mul_le_mul e v (abs_nonneg _) (by positivity)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.profile_limit
#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.square_error
