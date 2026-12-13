import Migration.FactorStart
import Migration.FactorTransport
import Migration.InitialMeanSignal

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open ExactInitial.Packed PhysicalModes GeometricRate
set_option maxHeartbeats 1000000

private theorem trial_angle (g : Table) :
    Differentiable ℝ (fun u => (g.signal (-64) u).re / 2^50) := by
  intro x
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (g.signal_deriv (-64) x)).div_const (2^50)).differentiableAt

private theorem trial_direction (w : Table) :
    Differentiable ℝ (fun u => w.signal (-64) u / (2:ℂ)^50) :=
  fun x => ((w.signal_deriv (-64) x).div_const (2^50)).differentiableAt

/-- The coefficient residual bounds the differential error in the
unitary transport equation after dividing by both dyadic scales. -/
theorem trial_residual (g w r : Table)
    (realg : ∀ x, g.signal (-64) x = star (g.signal (-64) x))
    (eq : ∀ x, (2:ℂ)^50 * w.dsignal (-64) x -
      Complex.I*g.dsignal (-64) x*w.signal (-64) x = r.signal (-128) x)
    (mass : r.mass*10^7 ≤ 2^100) (x : ℝ) :
    ‖deriv (fun u => w.signal (-64) u / (2:ℂ)^50) x -
      (((deriv (fun u => (g.signal (-64) u).re / 2^50) x : ℝ):ℂ)*Complex.I)*
        (w.signal (-64) x / 2^50)‖ ≤ 1/10^7 := by
  have e : (fun u => (((g.signal (-64) u).re / 2^50 : ℝ) : ℂ)) =
      (fun u => g.signal (-64) u / (2:ℂ)^50) := by
    funext u
    have re := realg u
    rw [Complex.star_def] at re
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.conj_eq_iff_re.mp re.symm]
  have dg := (trial_angle g x).hasDerivAt.ofReal_comp
  rw [e] at dg
  have dg' := dg.unique ((g.signal_deriv (-64) x).div_const (2^50))
  rw [((w.signal_deriv (-64) x).div_const (2^50)).deriv, dg']
  have num : w.dsignal (-64) x / (2:ℂ)^50 -
      g.dsignal (-64) x / 2^50 * Complex.I * (w.signal (-64) x / 2^50) =
      r.signal (-128) x / 2^100 := by
    rw [← eq x]
    ring
  rw [num, norm_div, norm_pow, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (div_le_div_of_nonneg_right (r.signal_norm_le (-128) x) (by positivity)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast mass

theorem table_slope (g w r : Table)
    (hg : origin g = (935370725598350,0))
    (hw : origin w = (759197520266160,831426320140589))
    (realg : ∀ x, g.signal (-64) x = star (g.signal (-64) x))
    (eq : ∀ x, (2:ℂ)^50 * w.dsignal (-64) x -
      Complex.I*g.dsignal (-64) x*w.signal (-64) x = r.signal (-128) x)
    (mass : r.mass*10^7 ≤ 2^100) {f A : ℝ → ℝ}
    (phase : ∀ x ∈ Icc 0 period, |f x - ((g.signal (-64) x).re / 2^50 + Real.pi)| ≤ 1/10^7)
    (trace : ∀ x ∈ Icc 0 period, |deriv A x - (w.signal (-64) x / (2:ℂ)^50).im| ≤ 1/10^7)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |deriv A x + (direction (f x)).im| ≤ 1/10^6 :=
  factor_slope (trial_angle g) (trial_direction w) (table_start g w hg hw)
    (fun y _ => trial_residual g w r realg eq mass y) phase trace x hx

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.trial_residual
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.table_slope

