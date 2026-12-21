import LengthGrowth.TwoEnds.SignedForce

/-! # Both endpoint angular velocities vanish and the full signed turning integral is constant -/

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

theorem Solution.dspin (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.spin t)
      (M.speed t * M.V t z + M.width t * M.rhs t z) (Icc 0 1) z := by
  have v := h.spatial t ht.le z hz
  have p := h.dP M ht hz
  have j := (h.derive M ht 3 hz).add (((v.pow 2).const_mul (3/2)).mul p)
  apply (j.neg.add (v.mul (h.dB M ht hz))).congr_deriv
  simp only [rhs,bendForce,Differential.generator,Pi.pow_apply,
    Nat.cast_ofNat]
  ring

def angle (t z : ℝ) := ∫ y in (0:ℝ)..z, M.width t * M.V t y

@[simp] theorem angle_origin (t : ℝ) : M.angle t 0 = 0 := by simp [angle]

theorem Regular.weighted (k : M.Regular) :
    Continuous (fun p : ℝ × ℝ => M.width p.1 * M.V p.1 p.2) :=
  (k.width.comp continuous_fst).mul k.curvature

theorem Regular.angle_cont (k : M.Regular) :
    Continuous (Function.uncurry M.angle) := moving_integral (f := fun t y => M.width t * M.V t y)
      (k.weighted M)

theorem Regular.dangle (k : M.Regular) (t z : ℝ) :
    HasDerivAt (M.angle t) (M.width t*M.V t z) z := by
  have c : Continuous (fun y => M.width t*M.V t y) :=
    continuous_const.mul (k.curvature.uncurry_left t)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) z)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem Solution.angle_time (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => M.angle r z) (M.spin t z) t := by
  refine arc_balance (f := fun r y => M.width r*M.V r y)
    (g := fun r y => M.speed r * M.V r y + M.width r * M.rhs r y)
    (h.toRegular.weighted M) ?_ (fun r hr y hy => (h.length r hr).mul (h.time M hr hy))
    ht (fun y hy => h.dspin M ht hy) (left_mem_Icc.mpr zero_le_one) (h.spin_edges M ht).1 hz
  intro a T ha hT
  exact (((h.toRegular.speed M).comp continuous_fst).mul h.curvature).continuousOn.add
    ((h.toRegular.width.comp continuous_fst).continuousOn.mul (h.rhs_cont M ha hT))

theorem Solution.turn_preserved (h : M.Solution) (ht : 0 ≤ t) :
    M.angle t 1 = M.angle 0 1 := by
  have d (r) (hr : r ∈ Ioo 0 t) : HasDerivAt (fun s => M.angle s 1) 0 r := by
    rw [← (h.spin_edges M hr.1).2]
    exact h.angle_time M hr.1 (right_mem_Icc.mpr zero_le_one)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((h.toRegular.angle_cont M).uncurry_right 1).continuousOn (f' := fun _ => (0:ℝ)) d
    intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using e.symm)

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.angle_time
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.turn_preserved
