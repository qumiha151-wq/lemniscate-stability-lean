import LengthGrowth.TwoEnds.RayLimits

/-! # Exact arclength proportions for the two arms -/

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


variable {z : ℝ}

open LengthGrowth.Winding
variable {r δ : ℝ}
variable {f : ℂ → ℝ}

def arcMean (M : Neumann.Data) (t : ℝ) (f : ℂ → ℝ) :=
  ∫ z in (0:ℝ)..1, f (M.locus t z)

theorem Evolution.arc_average (e : D.Evolution x) (t : ℝ) (c : Continuous f) :
    ((D.span x t).1 + (D.span x t).2) * arcMean (D.data x) t f =
      (D.span x t).1 * D.armMean x t (D.span x t).1 f +
      (D.span x t).2 * D.armMean x t (-(D.span x t).2) f := by
  let g := fun s => f (D.atLength x t s)
  have v : Continuous (D.atLength x t) := continuous_iff_continuousAt.mpr
    fun y => (e.length_d D t y).continuousAt
  have k : Continuous g := c.comp v
  have q := D.measure_eq x t g
  have w (z) : g (D.point x t z) = f ((D.data x).locus t z) := by
    unfold g atLength
    rw [e.point_index D]
  simp_rw [w] at q
  have a (r : ℝ) : (∫ y in (0:ℝ)..r, g y) = r*D.armMean x t r f := by
    have j := scaled_integral r 1 g
    rw [mul_one] at j
    exact j
  rw [← D.width_eq,arcMean,← q,← intervalIntegral.integral_add_adjacent_intervals
    (k.intervalIntegrable _ 0) (k.intervalIntegrable 0 _),
    intervalIntegral.integral_symm 0 _,a,a]
  ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.arc_average
