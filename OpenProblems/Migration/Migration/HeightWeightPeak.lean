import Migration.VariationBundle

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow
variable {P R α : ℝ} {Y : ℝ → ℂ}

/-- The two complementary arcs give twice the oscillation, even when
the observation point is given outside the reference period. -/
private theorem two_arcs {w v : ℝ → ℝ} (hp : 0 < P)
    (pw : Function.Periodic w P) (pv : Function.Periodic v P)
    (cv : Continuous v) (dv : ∀ u, HasDerivAt w (v u) u) (x y : ℝ) :
    2 * (w x - w y) ≤ ∫ u in (0:ℝ)..P, |v u| := by
  obtain ⟨z,hz,eq⟩ := pw.exists_mem_Ico hp x y
  have seg {a b : ℝ} (hab : a ≤ b) :
      |w b - w a| ≤ ∫ u in a..b, |v u| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => dv u)
      (cv.intervalIntegrable a b)]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  have left := (le_abs_self _).trans (seg hz.1)
  have right := (neg_le_abs _).trans (seg hz.2.le)
  have period_abs : Function.Periodic (fun u => |v u|) P := fun u => congrArg abs (pv u)
  have le := add_le_add left right
  rw [intervalIntegral.integral_add_adjacent_intervals (cv.abs.intervalIntegrable ..)
    (cv.abs.intervalIntegrable ..), period_abs.intervalIntegral_add_eq y 0, zero_add, pw y] at le
  rw [eq]
  linarith only [le]

/-- A pointwise exponential weight is controlled by its total geometric
mass. Periodicity gives a factor one half on the derivative contribution. -/
theorem peak_from_mass_half (hp : 0 < P) (hr : 0 < R) (ha : 0 ≤ α)
    (sy : ContDiff ℝ ∞ Y) (py : Function.Periodic Y P) (un : ∀ x, speed Y x = R) (x : ℝ) :
    Real.exp (α * (Y x).im) ≤ (1/(P*R) + α/2) *
      (∫ u in (0:ℝ)..P, Real.exp (α * (Y u).im) * speed Y u) := by
  let w := fun u => Real.exp (α * (Y u).im)
  let v := fun u => w u * (α * (deriv Y u).im)
  let d := fun u => w u * R
  let M := ∫ u in (0:ℝ)..P, d u
  have pw : Function.Periodic w P := fun u => by unfold w; rw [py u]
  have pd : Function.Periodic (deriv Y) P := by
    intro u
    rw [← deriv_comp_add_const (f := Y)]
    exact congrArg (fun g : ℝ → ℂ => deriv g u) (funext py)
  have pv : Function.Periodic v P := by
    intro u
    unfold v
    rw [pw u, pd u]
  have cw : Continuous w :=
    (continuous_const.mul (Complex.continuous_im.comp sy.continuous)).rexp
  have cd : Continuous d := cw.mul continuous_const
  have cv : Continuous v :=
    cw.mul (continuous_const.mul (Complex.continuous_im.comp (sy.continuous_deriv (by simp))))
  have dv (u : ℝ) : HasDerivAt w (v u) u := by
    have di : HasDerivAt (fun a => (Y a).im) (deriv Y u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
        (sy.differentiable (by simp) u).hasDerivAt
    exact (di.const_mul α).exp
  obtain ⟨y,_,miny⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) cw.continuousOn
  have low : w y ≤ 1 / (P*R) * M := by
    have le := intervalIntegral.integral_mono_on (μ:=volume) hp.le
      (intervalIntegrable_const (c := w y * R)) (cd.intervalIntegrable ..)
      (fun u hu => mul_le_mul_of_nonneg_right (miny hu) hr.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at le
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ (mul_pos hp hr)).mpr (by unfold M; linarith only [le])
  have cap (u : ℝ) (_ : u ∈ Icc 0 P) : |v u| ≤ α * d u := by
    have le : |(deriv Y u).im| ≤ R := (Complex.abs_im_le_norm _).trans_eq (un u)
    have pos : 0 < w u := Real.exp_pos _
    rw [show v u = w u * (α * (deriv Y u).im) from rfl, abs_mul, abs_of_pos pos,
      abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le ha) pos.le).trans_eq
      (by unfold d; ring)
  have hi := (two_arcs hp pw pv cv dv x y).trans
    (intervalIntegral.integral_mono_on hp.le (cv.abs.intervalIntegrable ..)
      ((cd.const_mul α).intervalIntegrable ..) cap)
  rw [intervalIntegral.integral_const_mul] at hi
  simp only [un]
  change w x ≤ (1/(P*R) + α/2) * M
  change 2 * (w x - w y) ≤ α * M at hi
  linarith only [low, hi]

theorem peak_from_mass (hp : 0 < P) (hr : 0 < R) (ha : 0 ≤ α)
    (sy : ContDiff ℝ ∞ Y) (py : Function.Periodic Y P) (un : ∀ x, speed Y x = R) (x : ℝ) :
    Real.exp (α * (Y x).im) ≤ (1/(P*R) + α) *
      (∫ u in (0:ℝ)..P, Real.exp (α * (Y u).im) * speed Y u) := by
  apply (peak_from_mass_half hp hr ha sy py un x).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (half_le_self ha))
    (intervalIntegral.integral_nonneg hp.le (fun u _ =>
      mul_nonneg (Real.exp_pos _).le (hr.le.trans_eq (un u).symm)))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.peak_from_mass_half
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.peak_from_mass

