import Migration.MildPhase

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- A shorter window balances the cost of two derivatives on a small
difference against the cost of the zeroth-order forcing. -/
def width (r : ℝ) : ℝ := (1/(160*r))^4

theorem width_pos {r : ℝ} (hr : 0 < r) : 0 < width r := by unfold width; positivity

theorem width_small {r : ℝ} (hr : 1 ≤ r) : width r < (1/25:ℝ)^4 := by
  unfold width
  have : 0 < r := by linarith
  apply pow_lt_pow_left₀ _ (by positivity) (by decide)
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem root_width {r : ℝ} (hr : 0 < r) : root (width r) = 1/(160*r) := by
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    exact (root_pow (width_pos hr).le).le
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (root_pos (width_pos hr)).le
    exact (root_pow (width_pos hr).le).ge

theorem scaled_budget {r v X : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (vs : v ≤ width r)
    (step : X ≤ 41/50*(r/40000)/(1/(160*r))^2 + 7/5*(3*r^3) +
      73/100*(64*r^4)*(4*root v)) : X ≤ 59/10*r^3 := by
  have le := root_le hv vs
  rw [root_width hr] at le
  apply step.trans
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 4)) (by positivity))).trans ?_
  field_simp
  linarith only [pow_pos hr 3]

variable {H a b r : ℝ} {θ : ℝ → ℝ → ℝ}

theorem full_readout (p : PhasePath H θ) (hr : 1 ≤ r)
    {q : ℝ → ℝ} (sq : ContDiff ℝ ∞ q) (pq : Function.Periodic q period)
    (gap : ∀ x, |iteratedDeriv 1 (θ a) x - iteratedDeriv 1 q x| ≤ r/40000)
    (jet : ∀ x, |iteratedDeriv 3 q x| ≤ 3*r^3) (x : ℝ) :
    ‖readout 3 (width r) (liftAngle (θ a)) x‖ ≤
      41/50*(r/40000)/(1/(160*r))^2 + 7/5*(3*r^3) := by
  have rp : 0 < r := by linarith
  have hs : 1/(160*r) ≤ 1/25 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply readout_compare (lift_smooth (p.smooth a)) (lift_periodic (p.periodic a))
    (w:=deriv (liftAngle q)) (contDiff_infty_iff_deriv.mp (lift_smooth sq)).2
    (periodic_deriv (lift_periodic pq)) (by positivity) hs _ _ x
  · intro y
    rw [← iteratedDeriv_one, ← iteratedDeriv_one,
      lift_jet (p.smooth a) (by decide : 1 ≤ 4),lift_jet sq (by decide : 1 ≤ 4),
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact gap y
  · intro y
    rw [← iteratedDeriv_succ',lift_jet sq (by decide : 2+1 ≤ 4),
      Complex.norm_real,Real.norm_eq_abs]
    exact jet y

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.width_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.width_small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.root_width
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.scaled_budget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.full_readout
