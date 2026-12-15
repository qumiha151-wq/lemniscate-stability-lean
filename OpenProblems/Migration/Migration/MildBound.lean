import Migration.MildScale

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {H b r : ℝ} {θ : ℝ → ℝ → ℝ}

theorem short_readout {v : ℝ} {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (hr : 1 ≤ r) (hv : 0 ≤ v) (vs : v ≤ width r)
    (jet : ∀ y, |iteratedDeriv 3 f y| ≤ 3*r^3) (x : ℝ) :
    ‖readout 3 v (liftAngle f) x‖ ≤ 7/5*(3*r^3) := by
  have sm' := lift_smooth sm
  have per' := lift_periodic per
  have cap (y : ℝ) : ‖iteratedDeriv 3 (liftAngle f) y‖ ≤ 3*r^3 := by
    rw [lift_jet sm (by decide : 3 ≤ 4),Complex.norm_real,Real.norm_eq_abs]
    exact jet y
  rcases hv.eq_or_lt with e|pos
  · rw [← e,readout_zero sm' per']
    linarith only [cap x,norm_nonneg (iteratedDeriv 3 (liftAngle f) x)]
  have c := sm'.continuous_iteratedDeriv 3 (by decide)
  have h := root_pos pos
  have u := (kernel_zero h (root_small hv (vs.trans (width_small hr).le))).readout_sup
    h c (periodic_iterated per' 3) cap x
  rw [pow_zero,div_one,root_pow hv] at u
  exact (congrArg norm (readout_move sm' per' 0 3 v x)).trans_le u

/-- For a full window the reference is used at one time.
No continuity of a choice of aligning phase is needed. -/
theorem phase_cap (p : PhasePath H θ) (hb : b ∈ Icc 0 H) (hr : 1 ≤ r)
    (launch : b ≤ width r → ∀ x, |iteratedDeriv 3 (θ 0) x| ≤ 3*r^3)
    (recent : ∀ v ∈ Icc 0 b, b-v ≤ width r →
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Function.Periodic q period ∧
        (∀ x, |iteratedDeriv 1 (θ v) x - iteratedDeriv 1 q x| ≤ r/40000) ∧
        (∀ x, |iteratedDeriv 3 q x| ≤ 3*r^3))
    (cost : ∀ v ∈ Icc 0 b, b-v ≤ width r → ∀ x, |phaseNonlin (θ v) x| ≤ 64*r^4)
    (x : ℝ) : |iteratedDeriv 3 (θ b) x| ≤ 59/10*r^3 := by
  let a := max 0 (b-width r)
  have rp : 0 < r := by linarith
  have ha : 0 ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le hb.1 (sub_le_self _ (width_pos rp).le)
  have len : b-a ≤ width r := by linarith only [show b-width r ≤ a from le_max_right _ _]
  have main := phase_third p ha hab hb.2 (len.trans_lt (width_small hr))
    (by positivity : 0 ≤ 64*r^4)
    (fun t ht => cost t ⟨ha.trans ht.1.le,ht.2.le⟩ (by linarith only [len,ht.1])) x
  apply scaled_budget rp (sub_nonneg.mpr hab) len
  apply main.trans
  refine add_le_add ?_ le_rfl
  rcases le_or_gt b (width r) with early|late
  · have e : a = 0 := max_eq_left (sub_nonpos.mpr early)
    rw [e,sub_zero]
    exact (short_readout (p.smooth 0) (p.periodic 0) hr hb.1 early (launch early) x).trans
      (le_add_of_nonneg_left (by positivity))
  · have e : b-a = width r := by
      rw [show a = b-width r from max_eq_right (sub_nonneg.mpr late.le)]
      ring
    rw [e]
    obtain ⟨q,sq,pq,gap,jet⟩ := recent a ⟨ha,hab⟩ len
    exact full_readout p hr sq pq gap jet x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.short_readout
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.phase_cap
