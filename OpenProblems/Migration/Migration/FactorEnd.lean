import Migration.FactorChecks
import Migration.FactorResidual
import Migration.FactorPositive
import Migration.FactorSignal
import Migration.FactorParseval

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate ExactInitial.Packed
namespace Fejer


/-- The low modes and the exact dyadic remainder together specify the
archived terminal angle, including the half turn in the physical comparison. -/
def endAngle (x : ℝ) : ℝ :=
  (sampleG.signal (-64) x).re / 2^50 + Real.pi + (sampleTail.signal (-224) x).re / 2^176

def certificate (x : ℝ) : ℝ := (sampleA.signal (-64) x).re / 2^100

theorem end_periodic : Function.Periodic endAngle period := by
  intro x
  rw [endAngle,endAngle,table_periodic (-64) sampleG x,table_periodic (-224) sampleTail x]

theorem end_continuous : Continuous endAngle := by
  have c (k : ℤ) (t : Table) : Continuous (t.signal k) :=
    continuous_iff_continuousAt.mpr fun x => (Table.signal_deriv k t x).continuousAt
  exact (((Complex.continuous_re.comp (c _ _)).div_const _).add continuous_const).add
    ((Complex.continuous_re.comp (c _ _)).div_const _)

theorem phase_fit (x : ℝ) :
    |endAngle x - ((sampleG.signal (-64) x).re / 2^50 + Real.pi)| ≤ 1/10^7 := by
  rw [endAngle,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^176)]
  refine (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (sampleTail.signal_norm_le (-224) x)) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast error_sums.2.2

theorem certificate_deriv (x : ℝ) : HasDerivAt certificate
    ((sampleA.dsignal (-64) x).re / 2^100) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Table.signal_deriv (-64) sampleA x)).div_const _

theorem certificate_periodic : Function.Periodic certificate period := by
  intro x
  rw [certificate,certificate,table_periodic (-64) sampleA x]

theorem is_square (x : ℝ) :
    certificate x = factorSquare (signal_support sampleZ (-64))
      (signal_coeff sampleZ (-64)) x / 2^100 := by
  rw [certificate,square_identity sampleZ sampleA widths.2.2 square_ok,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    signal_factor,factorSquare]

theorem positive (x : ℝ) : 0 ≤ certificate x := by
  rw [is_square,factorSquare]
  positivity

theorem square_mean :
    (∫ x in (0:ℝ)..period, certificate x) ≤ period*(88591/1000000) := by
  unfold certificate
  rw [intervalIntegral.integral_div,table_integral,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ period_pos.le
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  exact_mod_cast dc_bound

theorem spectral_mean :
    (∫ x in (0:ℝ)..period, certificate x) =
      (period * ∑ k ∈ signal_support sampleZ (-64), ‖signal_coeff sampleZ (-64) k‖^2) / 2^100 := by
  simp_rw [is_square]
  rw [intervalIntegral.integral_div,factorSquare_integral]

theorem fit (x : ℝ) (hx : x ∈ Icc 0 period) :
    |deriv certificate x + (direction (endAngle x)).im| ≤ 1/10^6 :=
  table_slope sampleG sampleW sampleR start_values.1 start_values.2
    (real_signal sampleG widths.1 angle_ok)
    (tangent_identity sampleG sampleW sampleR field_ok) error_sums.1
    (fun u _ => phase_fit u)
    (fun u _ => slope_trace sampleA sampleW sampleV
      (slope_identity sampleA sampleW sampleV widths.2.1 slope_ok) error_sums.2.1 u) x hx

theorem top (P : Panel) (hp : P.f 0 = endAngle) (scale : P.ρ 0 ≤ 919711/100000)
    (hY : (∫ x in (0:ℝ)..period, (P.Y 0 x).im) ≤ period*(-82191/100000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  apply P.top_factor_mean positive certificate_periodic
    (fun x => (certificate_deriv x).differentiableAt) _ scale hY square_mean
  rw [hp]
  exact fit

end Fejer

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.end_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.end_continuous
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.phase_fit
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.certificate_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.certificate_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.is_square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.positive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.square_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.spectral_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.fit
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.top
