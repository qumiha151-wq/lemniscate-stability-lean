import Migration.MildProject
import Migration.MildRead

/-! Transfer spatial derivatives from a periodic multiplier to a smooth
reference term before estimating its third spatial derivative. -/

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem readout_move {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (m l : ℕ) (v x : ℝ) :
    readout (m+l) v f x = readout m v (iteratedDeriv l f) x := by
  apply tsum_congr
  intro n
  rw [jet_coeff sm per,amp,amp,pow_add]
  ring

theorem readout_sub {f w : ℝ → ℂ} (cf : Continuous f) (per : Function.Periodic f period)
    (cw : Continuous w) (pw : Function.Periodic w period)
    (m : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    readout m (h^4) (fun y => f y - w y) x = readout m (h^4) f x - readout m (h^4) w x := by
  have s := readout_sum m hh cf per x
  have t := readout_sum m hh cw pw x
  rw [readout,readout,readout,s.tsum_eq,t.tsum_eq]
  apply HasSum.tsum_eq
  apply (s.sub t).congr_fun
  intro n
  rw [coeff_sub cf cw]
  ring

theorem readout_split {f w : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (sw : ContDiff ℝ ∞ w) (pw : Function.Periodic w period)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    readout 3 (h^4) f x = readout 2 (h^4) (fun y => deriv f y - w y) x +
      readout 0 (h^4) (iteratedDeriv 2 w) x := by
  have c := (contDiff_infty_iff_deriv.mp sm).2.continuous
  have d := readout_move sm per 2 1 (h^4) x
  rw [iteratedDeriv_one] at d
  rw [readout_sub c (periodic_deriv per) sw.continuous pw 2 hh x,
    ← readout_move sw pw 0 2,sub_add_cancel]
  exact d

theorem readout_compare {f w : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (sw : ContDiff ℝ ∞ w) (pw : Function.Periodic w period)
    {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/25) {D J : ℝ}
    (hd : ∀ y, ‖deriv f y-w y‖ ≤ D) (hj : ∀ y, ‖iteratedDeriv 2 w y‖ ≤ J) (x : ℝ) :
    ‖readout 3 (h^4) f x‖ ≤ 41/50*D/h^2 + 7/5*J := by
  have c : Continuous (fun y => deriv f y - w y) :=
    (contDiff_infty_iff_deriv.mp sm).2.continuous.sub sw.continuous
  have p : Function.Periodic (fun y => deriv f y - w y) period :=
    fun y => by simp only [periodic_deriv per y,pw y]
  have cw : Continuous (iteratedDeriv 2 w) := sw.continuous_iteratedDeriv 2 (by decide)
  rw [readout_split sm per sw pw hh]
  apply (norm_add_le ..).trans
  refine add_le_add ((kernel_two hh hs).readout_sup hh c p hd x) ?_
  simpa only [pow_zero,div_one] using
    (kernel_zero hh hs).readout_sup hh cw (periodic_iterated pw 2) hj x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_move
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_sub
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_split
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.readout_compare
