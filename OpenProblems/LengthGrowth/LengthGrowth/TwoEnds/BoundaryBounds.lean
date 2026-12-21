import LengthGrowth.TwoEnds.PureBounds

/-! # An exact one-weight bound for the stretch term and a two-weight bound in the core -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

theorem contact :
    Control mixed (fun (S : Strip a η C) x t s =>
      Chart.contact (truncated a (S.len t) s) (S.P.low x 0 t s) (S.P.low x 1 t s)
        (jac (S.len t) (S.P.move x t) s)) := by
  have p := (base h η C).add (low a η c 0).damping.bounded
  exact ((gap a k c).right p).mul (low a η c 1)

theorem outer :
    Control (across mixed) (fun (S : Strip a η C) => S.P.boundaryTerm) := by
  have p := (change a k c (by decide : 1 ≤ 4)).times (-2)
  exact (contact h k c).longer.add (p.mul (low a η c 0)).integrate

theorem remainder :
    Control (across mixed) (fun (S : Strip a η C) => S.P.rest) :=
  (pure h k c).keep.add (outer h k c)

theorem centerTerm :
    Control (across square) (fun (S : Strip a η C) x t s =>
      deriv (truncated a (S.len t)) s * S.P.pairTerm x t s) :=
  (slope h η C).left (pure h k c)

theorem atEnd :
    Control (across mixed) (fun (S : Strip a η C) x t _ => S.P.rest x t (S.len t)) :=
  (remainder h k c).endValue

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.remainder
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.centerTerm
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.atEnd
