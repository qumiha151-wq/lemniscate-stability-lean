import Migration.FactorMirror
import Migration.FactorMean
import Migration.InitialMeanSignal

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate ExactInitial.Packed
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

private theorem normalized_deriv (a : Table) (x : ℝ) :
    HasDerivAt (fun u => (a.signal (-64) u).re / 2^100)
      ((a.dsignal (-64) x).re / 2^100) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Table.signal_deriv (-64) a x)).div_const ((2:ℝ)^100)

/-- A nonnegative Fourier square controls the height through just its
zero coefficient, the slope error, and the mean height of the input. -/
theorem positive_panel (P : Panel) (z a : Table)
    (eq : ∀ x, a.signal (-64) x = z.signal (-64) x * star (z.signal (-64) x))
    (bound : dc (-64) a * 1000000 ≤ (88591:ℤ)*2^100)
    (err : ∀ x ∈ Icc 0 period, |deriv (fun u => (a.signal (-64) u).re / 2^100) x +
      (direction (P.f 0 x)).im| ≤ 1/10^6)
    (scale : P.ρ 0 ≤ 919711/100000)
    (hY : (∫ x in (0:ℝ)..period, (P.Y 0 x).im) ≤ period*(-82191/100000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  refine P.top_factor_mean (A := fun x => (a.signal (-64) x).re / 2^100)
    ?_ ?_ (fun x => (normalized_deriv a x).differentiableAt) err scale hY ?_
  · intro x
    rw [eq x,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    positivity
  · intro x
    exact congrArg (fun b : ℂ => b.re / 2^100) (table_periodic (-64) a x)
  · rw [intervalIntegral.integral_div,table_integral,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ period_pos.le
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    exact_mod_cast bound

/-- The imaginary part of the integral-coefficient residual is the
normalized derivative error times the positive factor 2^101. -/
theorem slope_trace (a w v : Table)
    (eq : ∀ x, (2:ℂ)*Complex.I*a.dsignal (-64) x -
      2^50*(w.signal (-64) x - star (w.signal (-64) x)) = v.signal (-64) x)
    (mass : v.mass*10^7 ≤ 2^101) (x : ℝ) :
    |deriv (fun u => (a.signal (-64) u).re / 2^100) x -
      (w.signal (-64) x / 2^50).im| ≤ 1/10^7 := by
  have pow : (2:ℂ)^50 = Complex.ofReal ((2:ℝ)^50) := by simp
  have im := congrArg Complex.im (eq x)
  rw [pow] at im
  norm_num [Complex.sub_im,Complex.star_def,Complex.mul_im,Complex.mul_re] at im
  have id :
      deriv (fun u => (a.signal (-64) u).re / 2^100) x -
        (w.signal (-64) x / 2^50).im = (v.signal (-64) x).im / 2^101 := by
    rw [(normalized_deriv a x).deriv,pow,Complex.div_ofReal_im]
    linarith only [im]
  rw [id,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^101)]
  have small := (Complex.abs_im_le_norm _).trans (Table.signal_norm_le (-64) v x)
  have cast : (v.mass:ℝ)*10^7 ≤ 2^101 := by exact_mod_cast mass
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_right small (by norm_num : (0:ℝ) ≤ 10^7)).trans cast

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.positive_panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.slope_trace
