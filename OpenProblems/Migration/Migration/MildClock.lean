import Migration.MildOrbit

open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow PhysicalModes

theorem constant_measure {Y : ℝ → ℂ} {r : ℝ} (un : ∀ x, speed Y x = r) :
    HeightWeight.moment 0 Y = period*r := by
  simp only [HeightWeight.moment, zero_mul, Real.exp_zero, one_mul, un,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The physical time spent on a native interval is at most its width
times the fourth power of the radius cap. -/
theorem clock_gap {H R b M : ℝ} {θ : ℝ → ℝ → ℝ}
    (h : PhasePath H θ) (hr : 0 < R) (rad : ∀ v ∈ Icc 0 b, radiusFromPhase R θ v ≤ M)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    runTime R θ b - runTime R θ s ≤ M^4 * (b-s) := by
  have hi := ((h.r_cont R).pow 4).intervalIntegrable s b (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.clock_rate R x) hi]
  calc
    _ ≤ ∫ _x in s..b, M^4 := intervalIntegral.integral_mono_on hs.2 hi intervalIntegrable_const
      (fun x hx => pow_le_pow_left₀ (metric_positive hr θ x).le
        (rad x ⟨hs.1.trans hx.1, hx.2⟩) 4)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem clock_window {H R b : ℝ} {θ : ℝ → ℝ → ℝ}
    (h : PhasePath H θ) (hr : 0 < R) (hb : b ∈ Icc 0 H)
    (rad : ∀ v ∈ Icc 0 b, radiusFromPhase R θ v ≤ 16) (s : ℝ) (hs : s ∈ Icc 0 b) :
    0 ≤ runTime R θ s ∧ runTime R θ s ≤ runTime R θ b ∧
    runTime R θ b - runTime R θ s ≤ 16^4 * (b-s) :=
  ⟨(runTime_zero R θ).symm.trans_le (h.clock_mono R hs.1), h.clock_mono R hs.2,
    clock_gap (h.shorten hb.2) hr rad s hs⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.constant_measure
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.clock_gap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.clock_window
