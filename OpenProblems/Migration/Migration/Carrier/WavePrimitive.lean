import Migration.Carrier.PointwiseDefect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Center the stationary wave residue and take a second periodic primitive -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation

def residual (x : ℝ) := wave x - (drift:ℂ)*(x:ℂ)
def offset := (∫ y in (0:ℝ)..2*π, residual y) / ((2*π:ℝ):ℂ)
def P (x : ℝ) := residual x - offset
def Q (x : ℝ) := ∫ y in (0:ℝ)..x, P y

theorem residual_smooth : ContDiff ℝ ∞ residual :=
  wave_smooth.sub (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem P_smooth : ContDiff ℝ ∞ P := residual_smooth.sub contDiff_const

theorem P_d (x : ℝ) : HasDerivAt P (T x - drift) x := by
  apply (((wave_d x).sub ((hasDerivAt_id' x).ofReal_comp.const_mul (drift:ℂ))).sub_const
    offset).congr_deriv
  simp

theorem P_period : Function.Periodic P (2*π) := by
  intro x
  have z : drift*(2*π) = step := div_mul_cancel₀ _ Real.two_pi_pos.ne'
  rw [P,P,residual,residual,wave_advance,Complex.ofReal_add,mul_add,← Complex.ofReal_mul drift,
    ← Complex.ofReal_mul drift,z]
  abel

theorem P_centered : (∫ x in (0:ℝ)..2*π, P x) = 0 := by
  unfold P
  rw [intervalIntegral.integral_sub (residual_smooth.continuous.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,Complex.real_smul,offset,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'),sub_self]

theorem Q_d (x : ℝ) : HasDerivAt Q (P x) x :=
  (P_smooth.continuous.integral_hasStrictDerivAt _ _).hasDerivAt

theorem Q_smooth : ContDiff ℝ ∞ Q := by
  rw [contDiff_infty_iff_deriv,show deriv Q = P from funext fun s => (Q_d s).deriv]
  exact ⟨fun s => (Q_d s).differentiableAt,P_smooth⟩

theorem Q_period : Function.Periodic Q (2*π) := by
  intro x
  rw [Q,Q,P_period.intervalIntegral_add_eq_add _ _
    (fun _ _ => P_smooth.continuous.intervalIntegrable ..),zero_add,P_centered,add_zero]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.P_centered
#print axioms MigrationGeometry.Carrier.Modulation.P_period
#print axioms MigrationGeometry.Carrier.Modulation.Q_period
#print axioms MigrationGeometry.Carrier.Modulation.Q_d
