import LengthGrowth.TwoEnds.PhysicalRadius

/-! # Weak convergence for all continuous tests with the physical arclength law -/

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

variable {Z : ℝ → ℝ → ℝ}

open LengthGrowth.Winding

theorem Trajectory.circular (h : D.Trajectory x Z) :
    CircularLimit (Winding.position (afterOne ((D.data x).mx Z))
      (afterOne ((D.data x).my Z))) (afterOne ((D.data x).mv Z)) := by
  let M := D.data x
  have k := h.material.smooth_flow M
  have v (t : ℝ) (ht : 0 ≤ t) :
      Continuous (afterOne (M.mv Z) t) ∧ ∀ z, 0 < afterOne (M.mv Z) t z :=
    ⟨continuous_const.mul (labels_change h.material.labels
      (add_nonneg ht zero_le_one)).continuous,k.immersed _ ht⟩
  have p (t : ℝ) (ht : 0 ≤ t) :
      Continuous (Winding.position (afterOne (M.mx Z)) (afterOne (M.my Z)) t) := by
    have d := k.smooth t ht
    exact (Complex.continuous_ofReal.comp d.1.continuous).add
      ((Complex.continuous_ofReal.comp d.2.1.continuous).mul continuous_const)
  obtain ⟨A,a,q⟩ := h.radius D
  exact ⟨⟨A,a,q⟩,all_tests (fun t _ => loopScale_pos (t+1)) (scale_ratio zero_le_one)
    v p a q (fun _ j => h.probability D j)⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.circular
