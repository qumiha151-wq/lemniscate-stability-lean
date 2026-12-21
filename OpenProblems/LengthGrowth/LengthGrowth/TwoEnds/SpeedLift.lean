import LengthGrowth.TwoEnds.SpeedDifference

/-! # Realization of the length correction in the velocity space -/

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
namespace Wing
variable (P : Wing l a.w η C)

open scoped Classical in
def liftRate (x : Sources) : Speed :=
  if m : MemLp (P.correction x) 2 half then m.toLp _ else 0

end Wing
namespace Gauge

theorem fade_norm {p : Speed} (k : 0 < η)
    (r : ∀ᵐ t ∂half, |p t| ≤ A * fade η t) :
    ‖p‖ ≤ A * (sqrt η)⁻¹ := by
  obtain ⟨b,e,h⟩ := fade_lift k (Lp.aestronglyMeasurable p) (by simpa only [Real.norm_eq_abs] using r)
  rwa [show p = b from Lp.ext e.symm]

namespace Strip
variable (S : Strip a η C)

theorem lift (hx : S.In x) :
    ⇑(S.P.liftRate x) =ᵐ[half] S.P.correction x := by
  obtain ⟨B,_,e⟩ := speed_estimate S.front S.weight S.cost
  have m : MemLp (S.P.correction x) 2 half := by
    apply ((fade_mem (div_pos S.weight (by norm_num : (0:ℝ)<2))).const_mul (B * ceiling S.R)).mono'
      (correction_cont S.front S.weight S.cost S hx).aestronglyMeasurable
    filter_upwards [half_pos] with t ht
    rw [Real.norm_eq_abs]
    exact (e S x x hx hx t ht.le).left
  rw [Wing.liftRate,dif_pos m]
  exact m.coeFn_toLp

theorem initial_zero : S.In 0 := by
  rw [In,norm_zero]
  exact (radius_pos _).le

theorem lift_zero : S.P.liftRate 0 = 0 := by
  apply Lp.ext
  filter_upwards [S.lift S.initial_zero,Lp.coeFn_zero ℝ 2 half] with t e z
  rw [e,correction_zero S.P t (zero_le_one.trans (S.length t)),z]
  rfl

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.lift
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.lift_zero
