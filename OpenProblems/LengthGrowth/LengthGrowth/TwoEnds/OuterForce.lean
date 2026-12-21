import LengthGrowth.TwoEnds.OuterDecay

/-! # The endpoint force differs from minus one half by an integrable function -/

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

theorem outer_cube {k r : ℝ} (hs : |k+1| ≤ r*(1/500)) (hr : 0 < r) (hu : r ≤ 1) :
    |k^3/2+1/2| ≤ r := by
  obtain ⟨p,q⟩ := abs_le.mp hs
  have z : |k| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have b : |(k^2-k+1)/2| ≤ 500 := by
    obtain ⟨a,d⟩ := abs_le.mp z
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg k]
  rw [show k^3/2 + 1/2 = (k+1)*((k^2-k+1)/2) by ring,abs_mul]
  exact (mul_le_mul hs b (abs_nonneg _) (by positivity)).trans_eq (by ring)

open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem Evolution.outer_force (e : D.Evolution x) (b : Accurate R a.w η C) :
    Integrable (fun t => (D.data x).bendForce t 0 + 1/2) half := by
  have i : Integrable (fun t => exp (-η*t)) half :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos D.weight) 0
  apply ((D.left.P.outer_integrable D.weight x).add i).mono'
    (((e.fixed_interval D).force_at_zero _).add continuousOn_const |>.aestronglyMeasurable
      measurableSet_Ioi)
  filter_upwards [half_pos,e.outer_second D] with t ht j
  change ‖(D.data x).bendForce t 0 + 1/2‖ ≤ _
  rw [Real.norm_eq_abs,Neumann.Data.bendForce,add_assoc]
  exact (abs_add_le _ _).trans (add_le_add j (outer_cube (e.outer_value D b ht.le)
    (exp_pos _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr D.weight.le) ht.le))))

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.outer_force
