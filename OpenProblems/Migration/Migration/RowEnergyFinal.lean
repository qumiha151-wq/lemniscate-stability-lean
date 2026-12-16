import Migration.RowEnergyTail

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem sine (n : ℕ) : rms (trig n) ≤ 1 := by
  have c : Continuous (trig n) := continuous_iff_continuousAt.mpr
    (fun x => (trig_deriv n x).continuousAt)
  have e : (∫ x in (0:ℝ)..period, trig n x ^ 2) ≤ (∫ _ in (0:ℝ)..period, (1:ℝ)) := by
    apply intervalIntegral.integral_mono_on period_pos.le
      ((c.pow 2).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    intro x _
    exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at e
  have a : rms (trig n)^2 ≤ 1 := by
    rw [square c]
    exact (div_le_one period_pos).mpr e
  nlinarith only [a]

variable (p : Arc) {n : ℕ} {s a δ : ℝ}

theorem adjusted (h : accepts p n = true) (hs : s ∈ Icc 0 1) (ha : |a| ≤ δ) :
    rms (p.changeJet n a s) ≤ (budget p n:ℝ)/unit + δ := by
  have c : Continuous (p.row n s) :=
    continuous_iff_continuousAt.mpr (fun x => (p.drow n s x).continuousAt)
  have e : p.changeJet n a s =
      fun x => (unit:ℝ)⁻¹*p.row n s x + (-(a*s))*trig n x := by
    funext x
    rw [Arc.changeJet,div_eq_inv_mul,neg_mul,sub_eq_add_neg]
  rw [e]
  apply (plus (continuous_const.mul c)).trans
  change rms (fun x => (unit:ℝ)⁻¹*p.row n s x) + rms (fun x => (-(a*s))*trig n x) ≤ _
  rw [scale,scale,abs_of_pos (inv_pos.mpr unit_pos),abs_neg,abs_mul,abs_of_nonneg hs.1,
    div_eq_inv_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (cap p n hs h) (inv_pos.mpr unit_pos).le)
    ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hs.1) (sine n)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ha))

theorem energy (hn : 0 < n) (h : accepts p n = true) (hs : s ∈ Icc 0 1)
    (ha : |a| ≤ δ) :
    jetEn n (p.angle a s) ≤ period * ((budget p n:ℝ)/unit + δ)^2 := by
  have c : Continuous (p.changeJet n a s) :=
    continuous_iff_continuousAt.mpr (fun x => (p.change_deriv n a s x).continuousAt)
  have t := pow_le_pow_left₀ (nonneg _) (adjusted p h hs ha) 2
  rw [square c,div_le_iff₀ period_pos,mul_comm _ period] at t
  rw [jetEn,p.actual hn]
  exact t

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.sine
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.adjusted
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.energy
