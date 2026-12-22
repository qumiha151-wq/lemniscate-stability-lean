import Migration.Carrier.Evolution.SmoothAverage

/-! # Smooth dependence of an integral on both endpoints and additional parameters -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E}

theorem unitAvg_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (unitAvg F) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing E with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (unitAvg_deriv h x).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (unitAvg_deriv h x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (unitAvg F) = unitAvg (paramD F) from
      funext fun x => (unitAvg_deriv h x).fderiv]
    exact ih (paramD_smooth h)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] in
theorem unitAvg_interval (F : P × ℝ → E) (x : P) :
    unitAvg F x = ∫ t in (0:ℝ)..1, F (x,t) := by
  rw [intervalIntegral.integral_of_le zero_le_one,unitAvg,integral_Icc_eq_integral_Ioc]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.unitAvg_smooth
#print axioms MigrationGeometry.Carrier.Evolution.unitAvg_interval
