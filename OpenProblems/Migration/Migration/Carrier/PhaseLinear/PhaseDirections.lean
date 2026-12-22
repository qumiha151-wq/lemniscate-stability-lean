import Migration.Carrier.PhaseLinear.PlaneFrame

/-! # The two real eigenvectors of the actual phase differential -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

open Modulation

theorem phase_on_frame {z : ℂ} (h : z ≠ 0) (u : ℂ) :
    phaseRate z (z*u) = (((‖z‖^4)⁻¹ : ℝ):ℂ) * (z * conj u) := by
  have g : conj z ≠ 0 := by simpa using h
  have k : (↑(‖z‖^4) : ℂ) = (z * conj z)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← pow_mul]
  rw [phaseRate,map_mul,Complex.ofReal_inv,k]
  field_simp

theorem axis_sign (j : Bool) : conj (axis j) = (Macro.sign j : ℂ) * axis j := by
  cases j <;> simp [axis,Macro.sign]

theorem phase_axis {z : ℂ} (h : z ≠ 0) (j : Bool) :
    phaseRate z (z*axis j) = (Macro.sign j * (‖z‖^4)⁻¹ : ℝ) • (z*axis j) := by
  rw [phase_on_frame h,axis_sign,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem phase_linear (z : ℂ) : IsLinearMap ℝ (phaseRate z) := by
  constructor
  · intro x y
    rw [phaseRate,phaseRate,phaseRate,map_add,add_div]
  intro r x
  rw [phaseRate,phaseRate,Complex.real_smul,Complex.real_smul,map_mul,
    Complex.conj_ofReal,mul_div_assoc]

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.phase_on_frame
#print axioms MigrationGeometry.Carrier.PhaseLinear.phase_axis
#print axioms MigrationGeometry.Carrier.PhaseLinear.phase_linear
