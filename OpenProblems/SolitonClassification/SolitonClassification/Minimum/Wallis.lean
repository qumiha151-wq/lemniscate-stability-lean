import SolitonClassification.Minimum.Winding

/-! # Moment comparison for the quartic oscillator -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

/-- Abstract Wallis argument. A two-periodic sequence whose one-step
growth is at most the ratio of successive integers must be constant. -/
theorem no_growth (p : ℕ → ℝ) (step : ∀ n,p (n+2)=p n)
    (growth : ∀ n : ℕ,((n:ℝ)+1)*p (n+1) ≤ ((n:ℝ)+2)*p n)
    (n : ℕ) : p (n+1) ≤ p n := by
  have i (k : ℕ) : p (n+2*k)=p n ∧ p (n+2*k+1)=p (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n+2*(k+1)=n+2*k+2 by omega,
        show n+2*k+2+1=n+2*k+1+2 by omega,step (n+2*k+1),step (n+2*k)]
      exact ih
  by_contra! h
  have d := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (p n/(p (n+1)-p n))
  rw [div_lt_iff₀ d] at hk
  have r := growth (n+2*k)
  rw [(i k).1,(i k).2] at r
  push_cast at r
  have c : 0 ≤ (n:ℝ)+k+1 := by positivity
  linarith only [hk,r,mul_nonneg c d.le]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

/-- Eliminate all special functions: the product of the zeroth and
second moments is determined by the elementary odd moments. -/
theorem wallis (I : ℕ → ℝ) (nn : ∀ n, 0 ≤ I n) (mono : ∀ n,I (n+1) ≤ I n)
    (recurrence : ∀ n : ℕ, ((n:ℝ)+3)*I (n+4)=((n:ℝ)+1)*I n) :
    I 0*I 2=2*I 1*I 3 := by
  let P (n : ℕ) := ((n:ℝ)+1)*I n*I (n+2)
  have r (n : ℕ) : P (n+2)=P n := by
    unfold P;push_cast
    rw [show n+2+2=n+4 by omega]
    linarith only [congrArg (fun a => a*I (n+2)) (recurrence n)]
  have g (n : ℕ) : ((n:ℝ)+1)*P (n+1) ≤ ((n:ℝ)+2)*P n := by
    have h := mul_le_mul (mono n) (mono (n+2)) (nn _) (nn _)
    unfold P;push_cast
    rw [show n+1+2=n+2+1 by omega]
    linarith only [mul_le_mul_of_nonneg_left h (show 0≤((n:ℝ)+1)*(n+2) by positivity)]
  have e : P 0=P 1 := le_antisymm ((r 0).symm.le.trans (no_growth P r g 1))
    (no_growth P r g 0)
  norm_num [P] at e
  exact e

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

/-- Moments on one lobe, in the smooth global angular parameter. -/
def moment (n : ℕ) := ∫ t in (0:ℝ)..π,height t^n*speed t

@[fun_prop] theorem hc : Continuous height := cont dheight
@[fun_prop] theorem sc : Continuous speed := speed_continuous
@[fun_prop] theorem vc : Continuous BernoulliGeometry.slope := cont dslope

theorem minor (t : ℝ) (h : t ∈ Icc (0:ℝ) π) : 0 ≤ height t ∧ height t ≤ 1 := by
  unfold height
  have r : 1 ≤ root t := by nlinarith [root_sq t,sq_nonneg (cos t),root_pos t]
  exact ⟨div_nonneg (sin_nonneg_of_mem_Icc h) (root_pos t).le,
    (div_le_one (root_pos t)).mpr ((sin_le_one t).trans r)⟩

theorem moment_nn (n : ℕ) : 0 ≤ moment n :=
  intervalIntegral.integral_nonneg pi_pos.le (fun t h =>
    mul_nonneg (pow_nonneg (minor t h).1 _) (speed_pos t).le)

theorem moment_mono (n : ℕ) : moment (n+1) ≤ moment n := by
  apply intervalIntegral.integral_mono_on pi_pos.le
    (((hc.pow _).mul sc).intervalIntegrable _ _) (((hc.pow _).mul sc).intervalIntegrable _ _)
  intro t h
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg (minor t h).1 _) (minor t h).2) (speed_pos t).le

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

def rate (t : ℝ) := BernoulliGeometry.slope t/3

theorem kinetic (t : ℝ) : rate t^2=1-height t^4 := by
  unfold rate BernoulliGeometry.slope height
  rw [←root_sq t]
  field_simp [(root_pos t).ne']
  have i : root t^2=2-sin t^2 := by linarith only [root_sq t,sin_sq_add_cos_sq t]
  rw [show root t^4=(root t^2)^2 by ring,i]
  linarith only [sin_sq_add_cos_sq t]

theorem rate_d (t : ℝ) : HasDerivAt rate (-2*height t^3*speed t) t := by
  apply ((dslope t).div_const (3:ℝ)).congr_deriv
  unfold speed curvature;ring

theorem height_d (t : ℝ) : HasDerivAt height (rate t*speed t) t := by
  apply (dheight t).congr_deriv
  unfold rate BernoulliGeometry.slope speed
  rw [←root_sq t]
  ring

theorem virial (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => height t^(n+1)*rate t)
      (((n:ℝ)+1)*(height t^n*speed t)-((n:ℝ)+3)*(height t^(n+4)*speed t)) t := by
  apply (((height_d t).pow (n+1)).mul (rate_d t)).congr_deriv
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  simp only [Pi.pow_apply]
  rw [pow_succ,pow_add]
  linear_combination ((n:ℝ)+1)*height t^n*speed t*(kinetic t)

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.no_growth
#print axioms ClosedSimilarity.Minimum.wallis
#print axioms ClosedSimilarity.Minimum.moment_nn
#print axioms ClosedSimilarity.Minimum.moment_mono
#print axioms ClosedSimilarity.Minimum.kinetic
#print axioms ClosedSimilarity.Minimum.virial
