import LengthGrowth.TwoEnds.ArcFlux

/-! # Normalized velocities relative to the left endpoint -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

theorem Solution.X_time (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.X r z) (M.dX t z) t := by
  refine arc_balance (f := fun r y => M.width r * cos (M.angle r y))
    (v := M.dX t)
    (g := fun r y => M.speed r * cos (M.angle r y) +
      M.width r * (-sin (M.angle r y) * M.spin r y))
    (h.toRegular.cos_row M) ?_ (fun r hr y hy => (h.length r hr).mul (h.angle_time M hr hy).cos)
    ht (fun y hy => h.dX_space M ht hy)
    (left_mem_Icc.mpr zero_le_one) ?_ hz
  · intro a T ha hT
    have c := Real.continuous_cos.comp (h.toRegular.angle_cont M)
    have j := Real.continuous_sin.comp (h.toRegular.angle_cont M)
    exact (((h.toRegular.speed M).comp continuous_fst).mul c).continuousOn.add
      ((h.toRegular.width.comp continuous_fst).continuousOn.mul
        (j.neg.continuousOn.mul (h.spin_cont M ha hT)))
  · simp [dX,(h.edges t ht.le).1]

theorem Solution.Y_time (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.Y r z) (M.dY t z + M.bendForce t 0) t := by
  refine arc_balance (f := fun r y => M.width r * sin (M.angle r y))
    (v := fun y => M.dY t y + M.bendForce t 0)
    (g := fun r y => M.speed r * sin (M.angle r y) +
      M.width r * (cos (M.angle r y) * M.spin r y))
    (h.toRegular.sin_row M) ?_ (fun r hr y hy => (h.length r hr).mul (h.angle_time M hr hy).sin)
    ht (fun y hy => (h.dY_space M ht hy).add_const _)
    (left_mem_Icc.mpr zero_le_one) ?_ hz
  · intro a T ha hT
    have c := Real.continuous_sin.comp (h.toRegular.angle_cont M)
    have j := Real.continuous_cos.comp (h.toRegular.angle_cont M)
    exact (((h.toRegular.speed M).comp continuous_fst).mul c).continuousOn.add
      ((h.toRegular.width.comp continuous_fst).continuousOn.mul
        (j.continuousOn.mul (h.spin_cont M ha hT)))
  · simp [dY,(h.edges t ht.le).1]

theorem Solution.horizontal_decay (h : M.Solution) (i : sin (M.angle 0 1) = 0) (ht : 0 ≤ t) :
    exp (t/2) * M.X t 1 = M.X 0 1 := by
  apply arc_decay ((h.toRegular.X_cont M).uncurry_right 1) _ ht
  intro r hr
  apply (h.X_time M hr (right_mem_Icc.mpr zero_le_one)).congr_deriv
  simp [dX,h.turn_preserved M hr.le,i,(h.edges r hr.le).2,neg_div]

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.X_time
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.Y_time
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.horizontal_decay
