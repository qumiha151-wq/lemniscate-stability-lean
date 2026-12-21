import LengthGrowth.TwoEnds.CurvatureIdentity

/-! # Smallness of the coefficients of derivatives of orders two to four -/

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

omit h in
theorem fourth :
    Control top (fun (S : Strip a η C) => S.P.coefficient 4) :=
  (gap_power a k c 4).long

omit h in
theorem third :
    Control top (fun (S : Strip a η C) => S.P.coefficient 3) :=
  (((change a k c (by decide : 2 ≤ 4)).times 6).right ((reciprocal a k c).pow 5)).long

omit k in
theorem profile (η : ℝ) :
    Control one (fun (S : Strip a η C) x t s => truncated a (S.len t) s + S.P.low x 0 t s) :=
  (base h η C).add (low a η c 0).damping.bounded

theorem squareGap :
    Control amp (fun (S : Strip a η C) x t s =>
      (1-(S.P.invJ x t s)^2)*(truncated a (S.len t) s + S.P.low x 0 t s)^2 -
        (2 * truncated a (S.len t) s + S.P.low x 0 t s)*S.P.low x 0 t s) := by
  have u := (low a η c 0).damping
  have p := ((base h η C).times 2).add u.bounded
  exact ((gap_power a k c 2).right ((profile h c η).pow 2)).sub (p.left u)

theorem secondOrder :
    Control top (fun (S : Strip a η C) => S.P.coefficient 2) := by
  have b := change a k c (by decide : 2 ≤ 4)
  have e := change a k c (by decide : 3 ≤ 4)
  have z := reciprocal a k c
  have u := (e.times 4).right (z.pow 5)
  have v := ((b.right b.bounded).times 15).right (z.pow 6)
  have w := (u.sub v).add ((squareGap h k c).times (5/2))
  refine w.long.congr ?_
  intro S x _ t s
  change _ = c2 _ _ _ _ _
  simp only [c2,Wing.invJ,Wing.deform,Strip.len,pow_two]

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.fourth
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.third
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.secondOrder
