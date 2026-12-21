import LengthGrowth.TwoEnds.ControlProfile

/-! # The quadratic part of the primitive retains both time weights -/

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
theorem potential (η : ℝ) :
    Control one (fun (S : Strip a η C) x t s =>
      Chart.potential (truncated a (S.len t) s) (S.P.low x 0 t s)) := by
  have p := base h η C
  have q := (low a η c 0).damping.bounded
  unfold Chart.potential
  simp only [div_eq_mul_inv]
  exact (((p.pow 2).times 3).add ((p.times 2).left q)).add
    ((q.pow 2).right (Control.constant a η C (2:ℝ)⁻¹))

theorem squareDensity :
    Control square (fun (S : Strip a η C) x t s =>
      squarePart (truncated a (S.len t) s) (S.P.low x 0 t s) (S.P.low x 1 t s)
        (jac (S.len t) (S.P.move x t) s)) := by
  have u := low a η c 0
  have v := low a η c 1
  have p := ((u.mul u).right (potential h c η)).right (jacobian a k c)
  unfold squarePart
  simp only [pow_two]
  exact ((reciprocal a k c).left (v.mul v)).sub p

theorem pure :
    Control (across square) (fun (S : Strip a η C) => S.P.pairTerm) := by
  have u := low a η c 0
  have v := low a η c 1
  have q : Control square (fun (S : Strip a η C) x t s =>
      -S.P.low x 0 t s * S.P.low x 1 t s + S.P.low x 0 t 0 * S.P.low x 1 t 0) :=
    (u.neg.mul v).add (u.center.mul v.center)
  exact q.longer.add (squareDensity h k c).integrate

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.squareDensity
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.pure
