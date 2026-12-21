import LengthGrowth.TwoEnds.SignedOffsets

/-! # Leading physical limits of energy and the dimensionless length-energy product -/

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

theorem Trajectory.energy (h : D.Trajectory x Z) :
    Tendsto (fun t => dilation t * D.bendEnergy x Z t / Real.log t) atTop (𝓝 a.w) := by
  obtain ⟨_,_,v⟩ := h.expansion D
  have u := log_normalize (f := fun t => loopScale (t+1)*D.bendEnergy x Z t) v
  have i := (scale_ratio zero_le_one).mul u
  rw [one_mul] at i
  apply i.congr
  intro t
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (loopScale_pos _).ne']

theorem Trajectory.product (h : D.Trajectory x Z) :
    Tendsto (fun t => 2*D.arcSize x Z t * D.bendEnergy x Z t / (Real.log t)^2)
      atTop (𝓝 (4*a.w^2)) := by
  obtain ⟨_,p,v⟩ := h.expansion D
  have u := log_normalize (f := fun t => loopScale (t+1)*D.bendEnergy x Z t) v
  have w := log_normalize (f := fun t => D.arcSize x Z t/(2*loopScale (t+1))) p
  rw [sq]
  apply ((w.mul u).const_mul 4).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have r := Real.log_pos ht
  have c := loopScale_pos (t+1)
  field_simp
  ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.energy
#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.product
