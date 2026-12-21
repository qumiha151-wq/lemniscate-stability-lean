import Migration.Carrier.WaveCurvature

/-! # Smooth Frenet frame and constant stress of the explicit wave -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem k_cont : Continuous k := continuous_iff_continuousAt.mpr fun s => (k_d s).continuousAt
theorem p_cont : Continuous p := continuous_iff_continuousAt.mpr fun s => (p_d s).continuousAt

theorem waves_smooth (m : ℕ) : ContDiff ℝ m k ∧ ContDiff ℝ m p := by
  induction m with
  | zero => simp only [Nat.cast_zero,contDiff_zero]; exact ⟨k_cont,p_cont⟩
  | succ m h =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
    rw [show deriv k = p from funext (fun s => (k_d s).deriv),
      show deriv p = fun s => -(k s)^3/2 from funext (fun s => (p_d s).deriv)]
    exact ⟨⟨fun s => (k_d s).differentiableAt,by simp,h.2⟩,
      fun s => (p_d s).differentiableAt,by simp,((h.1.pow 3).neg.div_const _)⟩

theorem k_smooth : ContDiff ℝ ∞ k := contDiff_infty.mpr fun m => (waves_smooth m).1
theorem p_smooth : ContDiff ℝ ∞ p := contDiff_infty.mpr fun m => (waves_smooth m).2

def tx (s : ℝ) := (k s)^2/(2*stress)
def ty (s : ℝ) := -p s/stress

theorem tx_d (s : ℝ) : HasDerivAt tx (-k s * ty s) s := by
  apply (((k_d s).pow 2).div_const _).congr_deriv
  simp only [ty,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
  have q := stress_pos
  field_simp

theorem ty_d (s : ℝ) : HasDerivAt ty (k s * tx s) s := by
  apply ((p_d s).neg.div_const _).congr_deriv
  unfold tx
  have q := stress_pos
  field_simp

theorem tangent_unit (s : ℝ) : tx s ^2+ty s ^2 = 1 := by
  unfold tx ty
  have q := stress_pos
  field_simp
  linear_combination 4 * stress_law s

theorem constant_stress (s : ℝ) :
    (k s)^2/2*tx s - p s*ty s = stress ∧ (k s)^2/2*ty s + p s*tx s = 0 := by
  unfold tx ty
  have q := stress_pos
  constructor
  · field_simp
    linear_combination 4 * stress_law s
  field_simp
  ring

theorem tx_period : Function.Periodic tx (2*π) := fun s => by rw [tx,tx,k_period s]
theorem ty_period : Function.Periodic ty (2*π) := fun s => by rw [ty,ty,p_period s]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.k_smooth
#print axioms MigrationGeometry.Carrier.p_smooth
#print axioms MigrationGeometry.Carrier.tangent_unit
#print axioms MigrationGeometry.Carrier.constant_stress
