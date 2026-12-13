import Migration.LabelGeometry
import Migration.LabelMatch
import Migration.LabelClamp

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


/-- Coordinates of one time panel. The observation time is elapsed
physical time from this launch to the common terminal time. -/
structure Panel where
  S : ℝ
  f : ℝ → ℝ → ℝ
  ρ : ℝ → ℝ
  b : ℝ → ℂ
  t : ℝ → ℝ
  size : 0 < S
  sf : ContDiff ℝ ∞ (Function.uncurry f)
  sr : ContDiff ℝ ∞ ρ
  sb : ContDiff ℝ ∞ b
  st : ContDiff ℝ ∞ t
  pf : ∀ s, Function.Periodic (f s) period
  hr : ∀ s ∈ Icc 0 S, 0 < ρ s
  small : ∀ s ∈ Icc 0 S, ‖centreDir f s‖ < 1
  t0 : 0 ≤ t 0
  positive : ∀ s ∈ Ioc 0 S, 0 < t s

namespace Panel
variable (P : Panel)

theorem start : (0:ℝ) ∈ Icc 0 P.S := ⟨le_rfl,P.size.le⟩
theorem final_mem : P.S ∈ Icc 0 P.S := ⟨P.size.le,le_rfl⟩

theorem extend :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, ‖centreDir P.f (χ s)‖ < 1) ∧
      (∀ s,0 < P.ρ (χ s)) ∧ (∀ s,0 < s → 0 < P.t (χ s)) ∧
      ∀ s ∈ Icc 0 P.S, χ =ᶠ[𝓝 s] id := by
  have nc (a : ℝ) (ha : a ∈ Icc 0 P.S) : ∃ x y, P.f a x ≠ P.f a y := by
    by_contra! eq
    have h := centre_avg P.f a
    simp_rw [fun x => eq x 0] at h
    rw [intervalIntegral.integral_const,sub_zero,Complex.real_smul] at h
    have nz : (period:ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
    have lt := P.small a ha
    rw [mul_left_cancel₀ nz h,unit_direction] at lt
    exact lt_irrefl _ lt
  obtain ⟨χ,sm,nc',pos,ht,eq⟩ := label_extend_time P.size P.sf P.sr nc P.hr
    P.st.continuous.continuousAt P.positive
  refine ⟨χ,sm,fun s => ?_,pos,ht,eq⟩
  have cf : Continuous (P.f (χ s)) := P.sf.continuous.comp (continuous_const.prodMk continuous_id)
  exact mean_strict cf (centre_avg P.f (χ s)) (P.pf _) (nc' s)

/-- Raw-data test; the cap on the discarded mean is intentionally loose. -/
theorem coarse_energy {s : ℝ} (lo : 15/2 ≤ P.ρ s) (sm : ‖centreDir P.f s‖ ≤ 1/10)
    (sl : ∀ x ∈ Icc 0 period, |deriv (P.f s) x| ≤ 370) :
    jetEn 1 (P.f s) ≤ 400^2 * (P.ρ s * (1-‖centreDir P.f s‖)^3) := by
  have sf : ContDiff ℝ ∞ (P.f s) := P.sf.comp (contDiff_const.prodMk contDiff_id)
  apply bend_from_slope sf sl (by linarith) sm (by norm_num)
  unfold period
  linarith only [lo, Real.pi_lt_d4]

theorem length_budget {u : ℝ} (hu : u ≤ 19/2) : period * u ≤ 60 := by
  refine (mul_le_mul_of_nonneg_left hu period_pos.le).trans ?_
  unfold period
  linarith only [Real.pi_lt_d4]

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.extend
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.coarse_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.length_budget
