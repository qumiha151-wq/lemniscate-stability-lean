import LengthGrowth.TwoEnds.PhysicalLengths

/-! # Continuous differentiability and a limiting displacement at each end -/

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

theorem span_c1 (hx : ‖x‖ ≤ radius R) (e : D.rates x = x.2) :
    ContDiffOn ℝ 1 (D.span x) (Ici 0) := by
  have r := uniqueDiffOn_Ici (0:ℝ)
  rw [contDiffOn_one_iff_derivWithin r]
  refine ⟨fun _ ht => (D.span_law hx e ht).differentiableWithinAt,?_⟩
  refine ((continuous_const (y := (a.w,a.w))).add (D.predicted_cont hx)).continuousOn.congr ?_
  intro t ht
  rw [(D.span_law hx e ht).derivWithin (r t ht),D.endFlux_eq hx ht]
  rfl

theorem span_limit (x : Sources) :
    Tendsto (fun t => D.span x t - (lengthAt l a.w t,lengthAt m a.w t))
      atTop (𝓝 (limitOf η (D.U.S x).2)) := by
  have j := (D.U.positions D.weight x).2.2.2
  apply j.congr
  intro t
  change D.U.offsets x t = (D.right.len t,D.left.len t) + D.U.offsets x t -
    (D.right.len t,D.left.len t)
  rw [add_sub_cancel_left]

theorem span_bound (hx : ‖x‖ ≤ radius R) (t : ℝ) :
    ‖D.span x t - (lengthAt l a.w t,lengthAt m a.w t)‖ ≤
      (sqrt η)⁻¹ * (C * sizeAt R) := by
  change ‖(D.right.len t,D.left.len t) + D.U.offsets x t - (D.right.len t,D.left.len t)‖ ≤ _
  rw [add_sub_cancel_left,sizeAt,← mul_assoc C]
  have c := zero_le_one.trans D.cost
  exact (D.U.position_size D.weight x t).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity))

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.span_c1
#print axioms LengthGrowth.TwoEnds.Motion.System.span_limit
#print axioms LengthGrowth.TwoEnds.Motion.System.span_bound
