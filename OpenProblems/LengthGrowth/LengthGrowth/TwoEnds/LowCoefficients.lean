import LengthGrowth.TwoEnds.HighCoefficients

/-! # The lower coefficients including nonlocal variation and coordinate transport -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

open Differential

omit k in
theorem zeroth (η : ℝ) :
    Control top (fun (S : Strip a η C) => S.P.coefficient 0) := by
  have u := (low a η c 0).damping
  have K := base h η C
  have v := u.bounded
  have r := ((((K.pow 3).times 10).add (((K.pow 2).times 10).left v)).add
    ((K.times 5).left (v.pow 2))).add (v.pow 3)
  exact (((u.times (-(5/2))).right (second h η C)).sub ((u.times (1/2)).right r)).long

theorem connection :
    Control amp (fun (S : Strip a η C) x t s =>
      let z := S.P.invJ x t s
      let b := S.P.deform 2 x t s
      let c := S.P.deform 3 x t s
      let f := S.P.deform 4 x t s
      let K := truncated a (S.len t) s
      let u := S.P.low x 0 t s
      f*z^5 - 10*b*c*z^6 + 15*b^3*z^7 + 5/2*(K+u)^2*b*z^3) := by
  have b := change a k c (by decide : 2 ≤ 4)
  have i := change a k c (by decide : 3 ≤ 4)
  have f := change a k c (by decide : 4 ≤ 4)
  have z := reciprocal a k c
  have p := (f.right (z.pow 5)).sub (((b.times 10).right i.bounded).right (z.pow 6))
  have q := ((b.right (b.bounded.pow 2)).times 15).right (z.pow 7)
  have j := ((((profile h c η).pow 2).times (5/2)).left b).right (z.pow 3)
  refine ((p.add q).add j).congr ?_
  intro S x _ t s
  dsimp only [Wing.invJ,Wing.deform,Strip.len]
  ring

theorem firstOrder :
    Control top (fun (S : Strip a η C) => S.P.coefficient 1) := by
  have u := (low a η c 0).damping
  have v := (low a η c 1).damping
  have z := reciprocal a k c
  have p := gap a k c
  have A := (((profile h c η).times 3).left (z.pow 2)).left v
  have B := ((slope h η C).times 6).left ((u.right z).sub ((base h η C).left p))
  have G := (background h η C).left p
  have T := (((variation h k c).absorb h k).add (transport h k c)).right z
  exact ((((connection h k c).sub A).sub B).sub G).long.add T

theorem coefficients (i : Fin 5) :
    Control top (fun (S : Strip a η C) => S.P.coefficient i) := by
  fin_cases i
  · exact zeroth h c η
  · exact firstOrder h k c
  · exact secondOrder h k c
  · exact third k c
  · exact fourth k c

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.zeroth
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.firstOrder
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.coefficients
