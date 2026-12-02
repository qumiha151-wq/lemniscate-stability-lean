import LengthGrowth.ActualFlow.ForceMaterialEquation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.ActualFlow.SmoothPeriodicImmersion
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

/-- Bending energy on an oriented arc between two fixed material labels. -/
def arcBendingEnergy (a b t : ℝ) : ℝ :=
  ∫ u in a..b, curvature (c.position t) u ^ 2 / 2 * speed (c.position t) u

/-- The boundary terms giving energy exchange between adjacent material arcs. -/
theorem arcBendingEnergy_flux (hf : c.IsNormalFEF) {t : ℝ} (ht : t ∈ I) (a b : ℝ) :
    let x := c.position t
    let flux := fun u => curvatureGradient x u * force x u -
      curvature x u * arcDerivative x (force x) u
    HasDerivAt (c.arcBendingEnergy a b)
      ((flux b - flux a) - ∫ u in a..b, force x u ^ 2 * speed x u) t := by
  let x := c.position t
  let g := speed x
  let k := curvature x
  let p := curvatureGradient x
  let F := force x
  let Fs := arcDerivative x F
  let Fss := arcDerivative x Fs
  let flux := fun u => p u * F u - k u * Fs u
  have sm := c.position_slice_smooth ht
  have reg := c.immersion t ht
  have cf := force_smooth sm reg
  have cs : ContDiff ℝ ∞ Fs := arcDerivative_smooth sm reg cf
  have ck : ContDiff ℝ ∞ k := curvature_smooth sm reg
  have cp : ContDiff ℝ ∞ p := curvatureGradient_smooth sm reg
  have cg : ContDiff ℝ ∞ g := speed_smooth sm reg
  have smoothFlux : ContDiff ℝ ∞ flux := (cp.mul cf).sub (ck.mul cs)
  have cdf := (contDiff_infty_iff_deriv.mp smoothFlux).2.continuous
  have boundary := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun u _ => (smoothFlux.differentiable (by simp) u).hasDerivAt)
    (cdf.intervalIntegrable a b)
  have time := hasDerivAt_intervalIntegral_of_jointC1 (a := a) (b := b)
    (F := fun v u => curvature (c.position v) u ^ 2 / 2 * speed (c.position v) u)
    c.time_open ((((c.curvature_joint_smooth.pow 2).div_const 2).mul
      c.speed_joint_smooth).of_le (by simp)) ht
  have point (u : ℝ) : deriv (fun v => curvature (c.position v) u ^ 2 / 2 *
      speed (c.position v) u) t = deriv flux u - F u ^ 2 * g u := by
    have dr := (((c.intrinsic_bending_rate hf ht u).pow 2).div_const 2).mul
      (c.speed_time_hasDerivAt ht u)
    have dF : HasDerivAt F (g u * Fs u) u :=
      hasDerivAt_speed_smul_arcDerivative reg (cf.differentiable (by simp)) u
    have ds : HasDerivAt Fs (g u * Fss u) u :=
      hasDerivAt_speed_smul_arcDerivative reg (cs.differentiable (by simp)) u
    have dflux := (((curvatureGradient_hasDerivAt sm reg u).mul dF).sub
      ((curvature_hasDerivAt sm reg u).mul ds))
    rw [show deriv (fun v => curvature (c.position v) u ^ 2 / 2 * speed (c.position v) u) t
        = _ from dr.deriv, (c.arcTurn_frameRate hf ht u).2,
      show deriv flux u = _ from dflux.deriv]
    dsimp only [bendingRate, Fss, Fs, F, p, k, g, x, force, Pi.pow_apply, Pi.mul_apply]
    ring
  apply time.congr_deriv
  change (∫ u in a..b, _) = (flux b - flux a) - ∫ u in a..b, F u ^ 2 * g u
  calc
    _ = ∫ u in a..b, deriv flux u - F u ^ 2 * g u :=
      intervalIntegral.integral_congr (fun u _ => point u)
    _ = _ := by rw [intervalIntegral.integral_sub (f := deriv flux)
      (g := fun u => F u ^ 2 * g u) (cdf.intervalIntegrable a b)
      (((cf.continuous.pow 2).mul cg.continuous).intervalIntegrable a b), boundary]

end LengthGrowth.ActualFlow.SmoothPeriodicImmersion

namespace LengthGrowth.WaveFormation

/-- Positive, unequal durations with upper bounds on both duration sums control
the number of waves, independently of the greatest and least duration. -/
theorem count_of_duration_budgets {ι : Type*} (waves : Finset ι) (duration : ι → ℝ)
    (hd : ∀ i ∈ waves, 0 < duration i) (angle spaceBound traceBound : ℝ)
    (hs : ∑ i ∈ waves, duration i ≤ spaceBound)
    (ht : ∑ i ∈ waves, angle ^ 2 / duration i ≤ traceBound) :
    ((waves.card : ℝ) * angle) ^ 2 ≤ spaceBound * traceBound := by
  have nonneg i (hi : i ∈ waves) := div_nonneg (sq_nonneg angle) (hd i hi).le
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul waves
    (r := fun _ => angle) (f := duration) (g := fun i => angle ^ 2 / duration i)
    (fun i hi => (hd i hi).le) nonneg (fun i hi => by
      exact le_of_eq (by field_simp [(hd i hi).ne']))
  have h := mul_le_mul hs ht (Finset.sum_nonneg nonneg)
    ((Finset.sum_nonneg fun i hi => (hd i hi).le).trans hs)
  simpa [nsmul_eq_mul] using cs.trans h

end LengthGrowth.WaveFormation

#print axioms LengthGrowth.ActualFlow.SmoothPeriodicImmersion.arcBendingEnergy_flux
#print axioms LengthGrowth.WaveFormation.count_of_duration_budgets
