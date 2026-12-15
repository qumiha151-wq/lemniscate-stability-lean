import Migration.SeedSecant
import Migration.SeedLaunch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

section
variable {u : ℝ → ℝ} {p : ℝ → ℂ} (h : Fits u p)
include h

private theorem integrated_shift {a : ℝ} (r : average (seedDir u a) = 0) :
    (∫ x in (0:ℝ)..period, seedDir u a x - (a:ℂ)*shift p x) =
    -(a:ℂ)*(∫ x in (0:ℝ)..period, shift p x) := by
  have cd : Continuous (seedDir u a) := (cseed h.diff.continuous).comp
    (continuous_const.prodMk continuous_id)
  have cs : Continuous (fun x => (a:ℂ)*shift p x) :=
    continuous_const.mul (cshift h.smooth.continuous)
  have v := r
  rw [average,smul_eq_zero] at v
  rw [intervalIntegral.integral_sub (cd.intervalIntegrable ..) (cs.intervalIntegrable ..),
    v.resolve_left (inv_ne_zero period_pos.ne'),intervalIntegral.integral_const_mul,zero_sub,neg_mul]

private theorem single {a b : ℝ} (v : (average (shift p)).re ≤ -2/5)
    (r : |a| ≤ 1/10^5 ∧ average (seedDir u a) = 0) (s : |b| ≤ 1/10^5 ∧ average (seedDir u b) = 0) : a = b := by
  let Y := fun (j x : ℝ) => seedDir u j x - (j:ℂ)*shift p x
  have cy (j : ℝ) : Continuous (Y j) := by
    have cd : Continuous (seedDir u j) := (cseed h.diff.continuous).comp
      (continuous_const.prodMk continuous_id)
    exact cd.sub (continuous_const.mul (cshift h.smooth.continuous))
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun x=>Y a x-Y b x) (C:=1/10^4*|a-b|) (fun x hx=>by
      rw [uIoc_of_le period_pos.le] at hx
      exact h.secant (Ioc_subset_Icc_self hx) r.1 s.1)
  rw [sub_zero,abs_of_pos period_pos,intervalIntegral.integral_sub
    ((cy a).intervalIntegrable ..) ((cy b).intervalIntegrable ..)] at e
  unfold Y at e
  rw [integrated_shift h r.2,integrated_shift h s.2,←sub_mul,show -(a:ℂ) - -(b:ℂ) = -((a:ℂ) - (b:ℂ)) by ring,←Complex.ofReal_sub,
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at e
  have w := Complex.abs_re_le_norm (average (shift p))
  have lo : 2/5 ≤ ‖average (shift p)‖ := by linarith only [w,v,neg_le_abs (average (shift p)).re]
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos),
    ←div_eq_inv_mul,le_div_iff₀ period_pos] at lo
  by_contra ne
  have pos := mul_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) period_pos
  linarith only [pos,e,mul_le_mul_of_nonneg_left lo (abs_nonneg (a-b))]

end

theorem Root.unique {a b : ℝ} (r : Root a) (s : Root b) : a = b :=
  single verified mean_neg r s

theorem unique_parameter : ∃! a, Root a := by
  obtain ⟨a,h⟩ := root_exists
  exact ⟨a,h,fun _ g => g.unique h⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.unique
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.unique_parameter
