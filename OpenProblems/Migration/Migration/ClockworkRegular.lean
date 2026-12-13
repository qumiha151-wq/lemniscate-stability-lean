import Migration.FluxFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false

/-- The smooth extended family is a regular constant-speed immersion at
every positive elapsed time. No energy bound is needed for this step. -/
theorem orbit_regular_all (P : Panel) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (P.orbit a t) ∧ (∀ x, deriv (P.orbit a t) x ≠ 0) ∧
    Function.Periodic (P.orbit a t) period ∧
      ∃ R : ℝ, 0 < R ∧ ∀ x, speed (P.orbit a t) x = R :=
  ⟨(P.run.B a).position_slice_smooth ht,(P.run.B a).immersion t ht,
    P.run.flows.periodic a t ht,P.run.flows.uniform a t ht⟩

theorem orbit_regular (P : Panel) (_bend : P.Bending) {a t : ℝ}
    (_ha : a ∈ Ioo 0 P.S) (ht : 0 < t) :
    ContDiff ℝ ∞ (P.orbit a t) ∧ (∀ x, deriv (P.orbit a t) x ≠ 0) ∧
    Function.Periodic (P.orbit a t) period ∧
      ∃ R : ℝ, 0 < R ∧ ∀ x, speed (P.orbit a t) x = R :=
  P.orbit_regular_all a ht

theorem upper_launch (P : Panel) {s : ℝ} (hs : s ∈ Icc 0 P.S) :
    HeightWeight.moment 0 (P.orbit s 0) ≤ period * P.ρ s := by
  have un (x : ℝ) : speed (P.orbit s 0) x = P.run.r s := by
    rw [P.launch_position hs, ← show (P.Y ∘ P.run.χ) s = P.Y s from
      congrArg P.Y (P.same hs)]
    exact P.run.data.equal_speed s x
  have le := P.run.data.radius_le s
  rw [Function.comp_apply,P.same hs] at le
  simp only [HeightWeight.moment, zero_mul, Real.exp_zero, one_mul, un,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left le period_pos.le

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_regular_all
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_regular
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.upper_launch
