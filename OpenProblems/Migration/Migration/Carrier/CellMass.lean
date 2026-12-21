import Migration.Carrier.PeriodicRange

/-! # The exact mass matrix of the two translation fields -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem moment_comm (f g : ℝ → ℝ) : moment f g = moment g f := by
  simp only [moment,mul_comm (f _) (g _)]

theorem moment_mix (cg : Continuous g) (ca : Continuous a) (cb : Continuous b)
    (U V : ℝ) : moment g (fun s => U*a s + V*b s) = U*moment g a + V*moment g b := by
  unfold moment prim
  simp only [mul_add,mul_left_comm (g _) U,mul_left_comm (g _) V]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul (cg.mul ca)).intervalIntegrable _ _
  exact (continuous_const.mul (cg.mul cb)).intervalIntegrable _ _

theorem mass_cross : moment ty tx = 0 := by
  have d (s : ℝ) : HasDerivAt (fun s => -(k s)^3/(6*stress^2)) (ty s * tx s) s := by
    apply (((k_d s).pow 3).neg.div_const _).congr_deriv
    simp only [Nat.cast_ofNat,ty,tx]
    ring
  unfold moment
  rw [prim_eq d (ty_cont.mul tx_cont),show k (2*π) = k 0 by simpa only [zero_add] using k_period 0,sub_self]

theorem mass_tx : moment tx tx = 2*π/3 := by
  have d (s : ℝ) : HasDerivAt (fun s => (s-k s*p s/stress^2)/3) (tx s * tx s) s := by
    apply (((hasDerivAt_id' s).sub (((k_d s).mul (p_d s)).div_const _)).div_const _).congr_deriv
    simp only [tx]
    have t := stress_pos
    field_simp
    linear_combination -4 * stress_law s
  unfold moment
  rw [prim_eq d (tx_cont.mul tx_cont),show k (2*π) = k 0 by simpa only [zero_add] using k_period 0]
  simp

theorem mass_ty : moment ty ty = 4*π/3 := by
  have d (s : ℝ) : HasDerivAt (fun s => s-prim (fun r => tx r * tx r) s)
      (ty s * ty s) s := by
    apply ((hasDerivAt_id' s).sub (prim_d (tx_cont.mul tx_cont) s)).congr_deriv
    simp only [Pi.mul_apply]
    linear_combination -tangent_unit s
  have e := mass_tx
  unfold moment at e ⊢
  rw [prim_eq d (ty_cont.mul ty_cont),prim_zero,e]
  ring

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.mass_cross
#print axioms MigrationGeometry.Carrier.mass_tx
#print axioms MigrationGeometry.Carrier.mass_ty
