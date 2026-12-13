import Migration.ContinuationMean

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes

/-- The mean fixes the constant translation when only pairwise oscillation is known. -/
theorem deviation_le {X Y : ℝ → ℂ} {M : ℝ} (cx : Continuous X) (cy : Continuous Y)
    (diff : ∀ x ∈ Icc 0 period, ∀ y ∈ Icc 0 period, ‖(X x-Y x)-(X y-Y y)‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc 0 period) : ‖X x-Y x‖ ≤ ‖meanX X-meanX Y‖ + M := by
  have c : Continuous (fun y => X y - Y y) := cx.sub cy
  have osc := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun y => (X x-Y x)-(X y-Y y)) (C:=M)
    (fun y hy => diff x hx y (by
      rw [uIoc_of_le period_pos.le] at hy
      exact Ioc_subset_Icc_self hy))
  have p : (period:ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  have av : ((∫ y in (0:ℝ)..period, (X x-Y x)-(X y-Y y))/(period:ℂ)) =
      (X x-Y x)-(meanX X-meanX Y) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable ..),
      intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      intervalIntegral.integral_sub (cx.intervalIntegrable ..) (cy.intervalIntegrable ..),
      meanX, meanX, sub_div, mul_div_cancel_left₀ _ p, sub_div]
  have b : ‖(X x-Y x)-(meanX X-meanX Y)‖ ≤ M := by
    rw [← av, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos period_pos,
      div_le_iff₀ period_pos]
    rw [sub_zero, abs_of_pos period_pos] at osc
    simpa only [mul_comm] using osc
  have tri := norm_add_le (meanX X-meanX Y) ((X x-Y x)-(meanX X-meanX Y))
  rw [add_comm, sub_add_cancel] at tri
  exact tri.trans (add_le_add le_rfl b)

/-- No continuity of the velocity fields is necessary in the mean-value step. -/
theorem slope_to_position {X Y : ℝ → ℂ} {v w : ℝ → ℂ} {M : ℝ}
    (dx : ∀ x, HasDerivAt X (v x) x) (dy : ∀ x, HasDerivAt Y (w x) x)
    (bd : ∀ x ∈ Icc 0 period, ‖v x-w x‖ ≤ M) (x : ℝ) (hx : x ∈ Icc 0 period) :
    ‖X x-Y x‖ ≤ ‖meanX X-meanX Y‖ + M*period := by
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun y => (dx y).continuousAt
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun y => (dy y).continuousAt
  have m : 0 ≤ M := (norm_nonneg _).trans (bd x hx)
  refine deviation_le cx cy ?_ x hx
  intro s hs t ht
  have a := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => ((dx u).sub (dy u)).hasDerivWithinAt) bd ht hs
  have dist : ‖s-t‖ ≤ period := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hs.1,ht.2], by linarith only [hs.2,ht.1]⟩
  exact a.trans (mul_le_mul_of_nonneg_left dist m)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.deviation_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.slope_to_position
