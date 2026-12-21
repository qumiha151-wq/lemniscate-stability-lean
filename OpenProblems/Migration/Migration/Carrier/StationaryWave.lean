import Migration.Carrier.WaveHeading

/-! # Stationary periodic free-elastica strand in actual plane coordinates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def wave (s : ℝ) : ℂ := (X s:ℂ) + (Y s:ℂ)*Complex.I
def T (s : ℝ) : ℂ := (tx s:ℂ) + (ty s:ℂ)*Complex.I
def N (s : ℝ) := Complex.I * T s

theorem heading_bounds (s : ℝ) : heading s ∈ Icc (-π/2) (π/2) := by
  have j := abs_le.mp (Real.abs_sin_le_one (heading s))
  rw [heading_sin] at j
  have v := tx_nonneg s
  have a := arctan_mono (show -1 ≤ ty s/(1+tx s) from
    (le_div_iff₀ (tx_offset s)).mpr (by linarith [j.1]))
  have b := arctan_mono (show ty s/(1+tx s) ≤ 1 from
    (div_le_iff₀ (tx_offset s)).mpr (by linarith [j.2]))
  rw [arctan_neg,arctan_one] at a
  rw [arctan_one] at b
  unfold heading
  exact ⟨by linarith,by linarith⟩

theorem T_norm (s : ℝ) : ‖T s‖ = 1 := by
  rw [T,Complex.norm_add_mul_I,tangent_unit,sqrt_one]

theorem N_norm (s : ℝ) : ‖N s‖ = 1 := by rw [N,norm_mul,Complex.norm_I,T_norm,one_mul]

theorem wave_d (s : ℝ) : HasDerivAt wave (T s) s :=
  (X_d s).ofReal_comp.add ((Y_d s).ofReal_comp.mul_const _)

theorem T_d (s : ℝ) : HasDerivAt T ((k s:ℂ)*N s) s := by
  apply ((tx_d s).ofReal_comp.add ((ty_d s).ofReal_comp.mul_const Complex.I)).congr_deriv
  unfold N T
  push_cast
  linear_combination -(k s:ℂ)*ty s*Complex.I_sq

theorem N_d (s : ℝ) : HasDerivAt N (-(k s:ℂ)*T s) s := by
  apply ((T_d s).const_mul Complex.I).congr_deriv
  rw [N]
  linear_combination (k s:ℂ)*T s*Complex.I_sq

theorem T_period : Function.Periodic T (2*π) := fun s => by
  rw [T,T,tx_period s,ty_period s]

theorem wave_advance (s : ℝ) : wave (s+2*π) = wave s + step := by
  rw [wave,wave,X_step,Y_period s,Complex.ofReal_add,add_right_comm]

theorem wave_injective : Function.Injective wave := by
  intro s t h
  apply X_strict.injective
  simpa [wave] using congrArg Complex.re h

theorem T_smooth : ContDiff ℝ ∞ T := by
  have a : ContDiff ℝ ∞ tx := (k_smooth.pow 2).div_const _
  have b : ContDiff ℝ ∞ ty := p_smooth.neg.div_const _
  exact (Complex.ofRealCLM.contDiff.comp a).add
    ((Complex.ofRealCLM.contDiff.comp b).mul contDiff_const)

theorem wave_smooth : ContDiff ℝ ∞ wave := by
  rw [contDiff_infty_iff_deriv,show deriv wave = T from funext (fun s => (wave_d s).deriv)]
  exact ⟨fun s => (wave_d s).differentiableAt,T_smooth⟩

theorem stationary (s : ℝ) : deriv (deriv k) s + (k s)^3/2 = 0 := by
  rw [show deriv k = p from funext (fun t => (k_d t).deriv),(p_d s).deriv,neg_div,neg_add_cancel]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.wave_d
#print axioms MigrationGeometry.Carrier.T_d
#print axioms MigrationGeometry.Carrier.wave_advance
#print axioms MigrationGeometry.Carrier.wave_injective
#print axioms MigrationGeometry.Carrier.stationary
