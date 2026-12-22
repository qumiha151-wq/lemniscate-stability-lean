import Migration.Carrier.Macro.ModelGain

/-! # The coefficient product in the model is exactly the shifted leading symbol -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

namespace Law
variable (D : Law a b d)
variable (l : a ≤ b)

theorem lead_coef (e f : Bool) (n : ℤ) :
    (D.leading e f).coef a b n =
    (if e=f then (sign f:ℂ) else 0) • D.rate.multiplier (direct l) n := by
  ext t
  rw [Factor.coef_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change cf 0 (fun x => (if e=f then (sign f:ℂ) else 0)*(D.c (t,x):ℂ)) n =
    _ * Evolution.coef D.c (1*t) n
  rw [cf_const_mul,one_mul]
  rfl

theorem shifted_product (i j : Slot) (x : Data a b) :
    HasSum (fun n => D.rate.multiplier (direct l) (i.2-n)*D.kernel l j n x)
      (D.drag l j i.2 x) := by
  have z := D.rate.product_series (direct l) (speed j) (i.2-j.2) x
  apply ((Equiv.subLeft i.2).hasSum_iff.mpr z).congr_fun
  intro n
  rw [Function.comp_apply,Equiv.subLeft_apply,show i.2-j.2-(i.2-n) = n-j.2 by omega]
  rfl

theorem damping_sum (i j : Slot) (x : Data a b) :
    HasSum (fun n =>
      ((magnitude j.2:ℂ) • (D.leading i.1 j.1).coef a b (i.2-n)) * D.kernel l j n x)
      (D.damping l i j x) := by
  by_cases y : i.1=j.1
  · rw [damping,if_pos y,smul_apply]
    apply ((D.shifted_product l i j x).const_smul _).congr_fun
    intro n
    rw [D.lead_coef l,if_pos y,smul_mul_assoc,smul_mul_assoc,smul_smul,speed,Complex.ofReal_mul,
      mul_comm (magnitude j.2:ℂ)]
  rw [damping,if_neg y,zero_apply]
  apply hasSum_zero.congr_fun
  intro n
  rw [D.lead_coef l,if_neg y]
  ext t
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,zero_mul,mul_zero,
    ContinuousMap.zero_apply]

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.damping_sum
