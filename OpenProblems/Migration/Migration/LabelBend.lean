import Migration.LabelSpeed

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



private theorem slope_density {u v d r ρ h b : ℝ} (pd : 0 < d)
    (pp : 0 < ρ) (ph : 0 < h) (hb : h ≤ b) (cost : |u| *b ≤ |v|)
    (der : d * (ρ*b) = r) :
    ρ*h^3*(u*d)^2 ≤ r*(v^2*d) := by
  have pb := ph.trans_le hb
  calc
    _ ≤ ρ*b^3*(u*d)^2 := by gcongr
    _ = (d * (ρ*b)) * ((|u| *b)^2*d) := by rw [mul_pow |u|,sq_abs]; ring
    _ ≤ (d * (ρ*b)) * (|v|^2*d) := by gcongr
    _ = _ := by rw [sq_abs,der]

/-- Integrated bending cost of correcting and reparametrising a tangent.
The change of variable supplies one factor of the speed back. -/
theorem projected_energy {f L : ℝ → ℝ} {g : ℂ} {r ρ e : ℝ}
    (sf : ContDiff ℝ ∞ f) (sl : ContDiff ℝ ∞ L) (pr : 0 < r) (pp : 0 < ρ)
    (small : ‖g‖ ≤ e) (cut : e < 1)
    (zero : L 0 = 0) (last : L period = period)
    (dl : ∀ x, HasDerivAt L (r / (ρ*‖direction (f (L x))-g‖)) x) :
    ρ*(1-e)^3 * jetEn 1 ((corrected g ∘ f) ∘ L) ≤ r * jetEn 1 f := by
  have sg := small.trans_lt cut
  have sc : ContDiff ℝ ∞ (corrected g ∘ f) :=
    (corrected_joint (f := fun _ => f) (g := fun _ => g)
      (sf.comp contDiff_snd) contDiff_const (fun _ => sg)).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
  have cf := (contDiff_infty_iff_deriv.mp sf).2.continuous
  have cl := (contDiff_infty_iff_deriv.mp sl).2.continuous
  have cc := (contDiff_infty_iff_deriv.mp (sc.comp sl)).2.continuous
  have ch := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := period) (f := L) (f' := deriv L) (g := fun y => (deriv f y)^2)
    (fun x _ => (sl.differentiable (by simp) x).hasDerivAt)
    cl.continuousOn (cf.pow 2)
  rw [zero,last] at ch
  simp only [jetEn,iteratedDeriv_one]
  rw [← ch, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on period_pos.le
    ((continuous_const.mul (cc.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul (((cf.comp sl.continuous).pow 2).mul cl)).intervalIntegrable _ _)
  intro x _
  have vp := mul_pos pp (factor_pos sg (f (L x)))
  have hd : 0 < deriv L x := by rw [(dl x).deriv]; exact div_pos pr vp
  have mul : deriv L x * (ρ*‖direction (f (L x))-g‖) = r := by
    rw [(dl x).deriv,div_mul_cancel₀ _ vp.ne']
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  rw [deriv_comp x (sc.differentiable (by simp) _) (sl.differentiable (by simp) x)]
  exact slope_density hd pp (sub_pos.mpr cut)
    ((sub_le_sub_left small 1).trans (factor_lower g _)) (corrected_slope sf sg (L x)) mul

theorem phase_energy_bound {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {V : ℝ}
    (slope : ∀ x ∈ Icc 0 period, |deriv f x| ≤ V) : jetEn 1 f ≤ period*V^2 := by
  simp only [jetEn,iteratedDeriv_one]
  have cf := (contDiff_infty_iff_deriv.mp sf).2.continuous
  calc
    _ ≤ ∫ _ in (0:ℝ)..period, V^2 := by
      apply intervalIntegral.integral_mono_on period_pos.le
        ((cf.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      intro x hx
      rw [Pi.pow_apply, ← sq_abs (deriv f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (slope x hx) _
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.projected_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.phase_energy_bound
