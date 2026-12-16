import PenalizedMigration.BasinOscillation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {F : ℝ → ℝ}

private theorem periodic_one (p : Function.Periodic F period) :
    Function.Periodic (iteratedDeriv 1 F) period := by
  rw [iteratedDeriv_one]
  intro x
  rw [←deriv_comp_add_const]
  exact congrArg (fun k : ℝ → ℝ => deriv k x) (funext p)

theorem angle_control (p : Function.Periodic F period) (s : ContDiff ℝ ∞ F)
    {a : ℝ} (ha : 0<a) (first : |F 0| < a)
    (last : energy (iteratedDeriv 3 F) < a^2) :
    ∀ u ∈ Icc 0 period, |F u| ≤ (1+period^3)*a := by
  have v : ∀ x, HasDerivAt F (iteratedDeriv 1 F x) x := by
    intro x
    simpa only [iteratedDeriv_zero] using diff_jet s 0 x
  have c₁ := s.continuous_iteratedDeriv (m:=1) (by decide)
  have c₂ := s.continuous_iteratedDeriv (m:=2) (by decide)
  have c₃ := s.continuous_iteratedDeriv (m:=3) (by decide)
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_zero (f':=iteratedDeriv 1 F)
    period_pos s.continuous.continuousOn (by simpa only [zero_add] using (p 0).symm)
    (fun t _ => v t)
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_zero (f':=iteratedDeriv 2 F)
    period_pos c₁.continuousOn (by simpa only [zero_add] using (periodic_one p 0).symm)
    (fun t _ => diff_jet s 1 t)
  have w (z : ℝ) (hz : z ∈ Icc 0 period) : |iteratedDeriv 2 F z| ≤ period*a := by
    have q := (oscillation (diff_jet s 2) c₃ (Ioo_subset_Icc_self hy) hz).trans
      (abs_bound c₃ ha last)
    rwa [ey,sub_zero] at q
  have k (z : ℝ) (hz : z ∈ Icc 0 period) :
      |iteratedDeriv 1 F z| ≤ period*(period*a) := by
    have q := from_bound (diff_jet s 1) c₂ w (Ioo_subset_Icc_self hx) hz
    rwa [ex,sub_zero] at q
  intro u hu
  have q := from_bound v c₁ k (left_mem_Icc.mpr period_pos.le) hu
  have triangle : |F u| ≤ |F u - F 0| + |F 0| := by
    simpa only [sub_add_cancel] using abs_add_le (F u-F 0) (F 0)
  linarith

/-- The initial phase and the third derivative control the entire
periodic lift. In particular no global branch comparison is needed. -/
theorem anchored (p : Function.Periodic F period) (s : ContDiff ℝ ∞ F)
    {a : ℝ} (ha : 0<a) (first : |F 0| < a)
    (last : energy (iteratedDeriv 3 F) < a^2) : deviation F < (cost*a)^2 := by
  have e := energy_bound s.continuous (angle_control p s ha first last)
  change energy F + energy (iteratedDeriv 3 F) < _
  apply lt_of_lt_of_le (add_lt_add_of_le_of_lt e last)
  have hp := period_pos
  unfold cost
  nlinarith only [mul_nonneg (pow_nonneg hp.le 3) (sq_nonneg a),sq_nonneg a]

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.angle_control
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.anchored
