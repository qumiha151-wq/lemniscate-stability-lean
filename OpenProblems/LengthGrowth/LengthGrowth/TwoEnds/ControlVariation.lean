import LengthGrowth.TwoEnds.BoundaryBounds

/-! # Pointwise control of the primitive and the length functional -/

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

omit k in
theorem linear (η : ℝ) :
    Control (across small) (fun (S : Strip a η C) => S.P.first) := by
  have K := base h η C
  have D := slope h η C
  have V := low a η c 0
  have W := low a η c 1
  have p := ((K.neg.left W).add (D.left V)).sub (D.center.left V.center)
  have q := (((second h η C).add (K.pow 3)).left V).integrate
  exact p.longer.sub (q.times 2)

theorem variation :
    Control (across small) (fun (S : Strip a η C) => S.P.variation) :=
  (linear h c η).add (remainder h k c).firstOrder

theorem changingRate :
    Control (across small) (fun (S : Strip a η C) x t _ =>
      S.P.variation x t (S.len t)) :=
  (variation h k c).endValue

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.linear
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.variation
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.changingRate
