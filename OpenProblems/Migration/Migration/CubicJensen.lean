import Migration.CubicLocal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A lower bound for the logarithmic radius speed controls the first
jet once the second is bounded in the mean. -/
theorem energy_by_stress {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {A B L : ℝ}
    (rate : -L ≤ logRate f)
    (av : 2 * (∫ x in (0:ℝ)..period, iteratedDeriv 2 f x ^ 2) ≤ period * B) :
    2*A*jetEn 1 f ≤ period * (B+2*L+A^2) := by
  have cv := continuous_iff_continuousAt.mpr (fun x => (diff_jet sf 1 x).continuousAt)
  have cw := continuous_iff_continuousAt.mpr (fun x => (diff_jet sf 2 x).continuousAt)
  have cs := continuous_stress (sf.of_le (by decide))
  have left : Continuous (fun x => 2*A*(iteratedDeriv 1 f x)^2) := by fun_prop
  have r : Continuous (fun x => 2*((iteratedDeriv 2 f x)^2-stress f x)) := by fun_prop
  have u : Continuous (fun x => 2*((iteratedDeriv 2 f x)^2-stress f x)+A^2) := by fun_prop
  have c : Continuous (fun x => (iteratedDeriv 2 f x)^2) := by fun_prop
  have le := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (left.intervalIntegrable ..) (u.intervalIntegrable ..)
    (fun x _ => by
      dsimp only [stress]
      linarith only [sq_nonneg ((iteratedDeriv 1 f x)^2-A)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (r.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (c.intervalIntegrable ..) (cs.intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at le
  rw [logRate,average,le_div_iff₀ period_pos] at rate
  unfold jetEn
  linarith only [rate,av,le]

theorem template_bounds {f : ℝ → ℝ} {r : ℝ} (t : Panel.Template r f)
    (rp : 0 < r) (ru : r ≤ 263) (x : ℝ) :
    |iteratedDeriv 2 f x| ≤ 132000 ∧ |iteratedDeriv 1 f x * iteratedDeriv 3 f x| ≤ 27500000000 := by
  have a := t.bend x
  have b := t.slope x
  rw [rootJet,pow_one,abs_div,abs_of_pos rp,div_le_iff₀ rp] at a
  rw [rootJet,abs_div,abs_of_pos (pow_pos rp 2),div_le_iff₀ (pow_pos rp 2)] at b
  constructor
  · linarith only [b,pow_le_pow_left₀ rp.le ru 2]
  · rw [abs_mul]
    have v : |iteratedDeriv 1 f x| ≤ 500 := by linarith only [a,ru]
    have j : |iteratedDeriv 3 f x| ≤ 55000000 := by
      linarith only [t.raw rp x,pow_le_pow_left₀ rp.le ru 3]
    exact (mul_le_mul v j (abs_nonneg _) (by norm_num)).trans (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.energy_by_stress
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.template_bounds
