import BernoulliFlow.EntryScale

/-! # Turning an equation error into a curvature error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem cubic_bound {u v : ℝ} (a : |u| ≤ 3) (b : |v| ≤ 3) :
    (u-v)*(2/9*(u^3-v^3)) ≤ 6*(u-v)^2 := by
  have l := pow_le_pow_left₀ (abs_nonneg u) a 2
  have m := pow_le_pow_left₀ (abs_nonneg v) b 2
  rw [sq_abs] at l m
  have j : 2/9*(u^2+u*v+v^2) ≤ 6 := by
    linarith only [l,m,sq_nonneg (u-v)]
  linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg (u-v))]

theorem velocity_est : rms velocity^2 ≤ 6*rms delta^2+0.00049*rms delta := by
  let w (t : ℝ) := -2/9*K t^3-barA t
  have cw : Continuous w := by unfold w;fun_prop
  have d (t : ℝ) : HasDerivAt velocity (w t) t := (D_d t).sub (barD_d t)
  have i := av_parts delta_p (period_d delta_p delta_d) delta_d d velocity_c cw
  have b (t : ℝ) : -(delta t*w t) ≤ 6*delta t^2+delta t*oscErr t := by
    unfold delta w oscErr
    linarith only [cubic_bound (K_bound t) (bar_bound t)]
  have k := av_le (f:=fun t => -(delta t*w t))
    (g:=fun t => 6*delta t^2+delta t*oscErr t) (by fun_prop) (by fun_prop) b
  have a := (le_abs_self _).trans ((r_cs delta_c oscErr_c).trans
    (mul_le_mul_of_nonneg_left osc_small (rn _)))
  rw [av_neg,av_add (by fun_prop) (by fun_prop),av_sm,←rsq] at k
  rw [show av (fun t => velocity t*velocity t)=rms velocity^2 by
    rw [rsq];simp only [sq]] at i
  linarith only [i,k,a]

theorem approximation : rms delta < 0.00025 := by
  by_contra! h
  have j := sine_gap (K_modes.sub bar_modes K_c barK_c) delta_p delta_d velocity_c
  change 9*rms delta^2 ≤ rms velocity^2+16*fund delta^2 at j
  have k := pow_le_pow_left₀ (abs_nonneg _) (first_loss h) 2
  rw [sq_abs] at k
  linarith only [j,k,velocity_est,mul_le_mul_of_nonneg_right h (rn delta),h]

theorem approximation_D : rms velocity < 0.00072 := by
  apply (sq_lt_sq₀ (rn _) (by norm_num)).mp
  linarith only [approximation,pow_le_pow_left₀ (rn _) approximation.le 2,velocity_est]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.cubic_bound
#print axioms BernoulliFlow.Entry.velocity_est
#print axioms BernoulliFlow.Entry.approximation
#print axioms BernoulliFlow.Entry.approximation_D
