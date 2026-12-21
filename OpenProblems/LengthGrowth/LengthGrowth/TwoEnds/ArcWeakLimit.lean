import LengthGrowth.TwoEnds.ArcAverages

/-! # Combining limits with variable positive arclength weights -/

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

theorem average_near {L M x y z c ε : ℝ} (h : 0 < L) (k : 0 < M)
    (j : (L+M)*z = L*x+M*y) (u : |x-c| < ε) (v : |y-c| < ε) : |z-c| < ε := by
  have f := mul_lt_mul_of_pos_left u h
  have g := mul_lt_mul_of_pos_left v k
  rw [← mul_lt_mul_iff_right₀ (add_pos h k)]
  calc
    _ = |L*(x-c)+M*(y-c)| := by
      rw [← abs_of_pos (add_pos h k),← abs_mul]
      congr 1
      linear_combination j
    _ ≤ |L*(x-c)|+|M*(y-c)| := abs_add_le _ _
    _ < _ := by
      rw [abs_mul,abs_mul,abs_of_pos h,abs_of_pos k,add_mul]
      exact add_lt_add f g

theorem Evolution.arc_limit (e : D.Evolution x) (b : Accurate R a.w η C) (h : Winding.Test f) :
    Tendsto (fun t => arcMean (D.data x) t f) atTop (𝓝 (uniform f)) := by
  obtain ⟨p,q⟩ := e.arm_limits D b h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp p _ he,Metric.tendsto_nhds.mp q _ he] with t v w
  rw [Real.dist_eq] at v w ⊢
  exact average_near (e.coupled.positive t).1 (e.coupled.positive t).2
    (e.arc_average D t h.cont) v w

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.arc_limit
