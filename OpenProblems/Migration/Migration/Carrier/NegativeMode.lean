import Migration.Carrier.AngleConstraint

/-! # An explicit negative direction with exact Rayleigh quotient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def bending : Jet where
  v := k
  u := p
  w := fun s => -(k s)^3/2
  z := fun s => -3/2*(k s)^2*p s
  r := fun s => -3*k s*(p s)^2 + 3/4*(k s)^5
  dv := k_d
  du := p_d
  dw s := by
    apply (((k_d s).pow 3).neg.div_const 2).congr_deriv
    simp only [Nat.cast_ofNat]
    ring
  dz s := by
    apply ((((k_d s).pow 2).const_mul (-3/2)).mul (p_d s)).congr_deriv
    simp only [Nat.cast_ofNat,Pi.pow_apply]
    ring
  cr := (((continuous_const.mul k_cont).mul (p_cont.pow 2)).add
    (continuous_const.mul (k_cont.pow 5)))

theorem negative_d (s : ℝ) :
    HasDerivAt (fun x => 9/5*(k x)^3*p x)
      (bending.v s * bending.J s + 2/5*stress^2*(k s)^2) s := by
  apply ((((k_d s).pow 3).const_mul (9/5)).mul (p_d s)).congr_deriv
  simp only [J,bending,Nat.cast_ofNat,Pi.pow_apply]
  linear_combination 2/5*(k s)^2 * stress_law s

theorem negative_ratio :
    bending.energy = -(2/5)*stress^2*(∫ s in (0:ℝ)..2*π, (k s)^2) := by
  have i := (bending.cv.mul bending.cJ).intervalIntegrable (μ := volume) 0 (2*π)
  have v := (k_cont.pow 2).intervalIntegrable (μ := volume) 0 (2*π)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => negative_d s)
    (i.add (v.const_mul (2/5*stress^2)))
  have z : k (2*π) = 0 := by simpa only [zero_add,k_zero] using k_period 0
  erw [intervalIntegral.integral_add i (v.const_mul _),
    intervalIntegral.integral_const_mul,z,k_zero] at e
  simp only [Pi.pow_apply,Pi.mul_apply] at e
  unfold energy
  linarith

theorem square_integral : (∫ s in (0:ℝ)..2*π, (k s)^2) = 2*stress*step := by
  unfold step X tx
  rw [intervalIntegral.integral_div,mul_div_cancel₀ _ (mul_pos two_pos stress_pos).ne']

theorem negative_mode : bending.energy < 0 := by
  rw [negative_ratio,square_integral]
  have q := step_pos
  have v := stress_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos v))
    (by positivity)

theorem negative_width : bending.jump = -2*stress := by
  change p π - p 0 = _
  rw [p_pi,p_zero]
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.negative_ratio
#print axioms MigrationGeometry.Carrier.Jet.negative_width
