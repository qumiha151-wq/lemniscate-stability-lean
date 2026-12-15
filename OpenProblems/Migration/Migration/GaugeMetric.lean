import Migration.CubicFinal
import Migration.FourierLaunchFourthChain
import Migration.ProjectionJets

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- All the data needed to compare a closed tangent with its original
angle. The ratio of radii is determined, up to the closure error, just
by the degree-one condition on the label. -/
structure Gauge (f L : ℝ → ℝ) (g : ℂ) (m : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  tiny : ‖g‖ ≤ 1/10^18
  zero : L 0 = 0
  last : L period = period
  slope : ∀ x, HasDerivAt L (m / ‖direction (f (L x))-g‖) x

namespace Gauge
variable {f L : ℝ → ℝ} {g : ℂ} {m : ℝ} (h : Gauge f L g m)
include h

theorem small : ‖g‖ < 1 := h.tiny.trans_lt (by norm_num)

theorem ratio : |m-1| ≤ ‖g‖ := by
  have d (x : ℝ) := (h.slope x).sub (hasDerivAt_id' x)
  have c : Continuous (fun x => L x - x) :=
    continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨y,_,e⟩ := exists_hasDerivAt_eq_zero period_pos c.continuousOn
    (by simp only [h.zero,h.last,sub_self]) (fun x _ => d x)
  have r := (div_eq_iff (factor_pos h.small (f (L y))).ne').mp (sub_eq_zero.mp e)
  rw [r,one_mul]
  exact abs_le.mpr ⟨by linarith only [factor_lower g (f (L y))],
    by linarith only [factor_upper g (f (L y))]⟩

theorem density (x : ℝ) :
    HasDerivAt L (inverseDensity m g (f (L x))) x := by
  have e (p : ℝ) : direction p - g = direction p * ProjectedAngle.residual g p := by
    have cancel : direction p * direction (-p) = 1 := by
      unfold direction
      rw [←Complex.exp_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]
    unfold ProjectedAngle.residual
    linear_combination g * cancel
  apply (h.slope x).congr_deriv
  rw [e,norm_mul,unit_direction,one_mul,inverseDensity_eq h.small]

theorem close (x : ℝ) : |inverseDensity m g (f (L x))-1| ≤ 4/10^18 := by
  rw [←(h.density x).deriv,(h.slope x).deriv]
  let b := ‖direction (f (L x))-g‖
  have bp : 0 < b := factor_pos h.small _
  have lo : 1-‖g‖ ≤ b := factor_lower _ _
  have hi : b ≤ 1+‖g‖ := factor_upper _ _
  rw [show m/b-1 = (m-b)/b by field_simp,abs_div,abs_of_pos bp,div_le_iff₀ bp]
  obtain ⟨l,u⟩ := abs_le.mp h.ratio
  exact abs_le.mpr ⟨by linarith only [h.tiny,l,lo,hi],by linarith only [h.tiny,u,lo]⟩

theorem displacement {x : ℝ} (hx : x ∈ Icc 0 period) : |L x-x| ≤ 28/10^18 := by
  have b := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => ((h.density y).sub (hasDerivAt_id' y)).hasDerivWithinAt)
    (C:=4/10^18) (fun y _ => by rw [Real.norm_eq_abs]; exact h.close y)
    (left_mem_Icc.mpr period_pos.le) hx
  simp only [Pi.sub_apply,h.zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at b
  have pu : period ≤ 7 := by unfold period; linarith only [Real.pi_lt_d2]
  linarith only [b,hx.2,pu]

end Gauge

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.ratio
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.density
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.close
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.displacement
