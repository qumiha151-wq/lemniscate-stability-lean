import SolitonClassification.RotationReturnMoments

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.PeriodicSupportProfile

/-- The moment of inertial radius squared is controlled by the
tangential support norm on every return to the origin. -/
theorem return_radius_bound {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    (lr : l < r) (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0) :
    3 * ((∫ s in l..r,z.p s^2)+(∫ s in l..r,z.q s^2))^2 ≤
      (r-l)^3 * (∫ s in l..r,z.q s^2) := by
  let τ := fun s : ℝ => s - (l+r)/2
  have dτ (s : ℝ) : HasDerivAt τ 1 s := (hasDerivAt_id' s).sub_const _
  have ct : Continuous τ := continuous_id.sub continuous_const
  let X := fun s => τ s*(z.p s^2 + z.q s^2)
  have dX (s : ℝ) : HasDerivAt X (z.p s^2 + z.q s^2 + 2*(τ s*z.q s)) s := by
    apply ((dτ s).mul (((z.dp s).pow 2).add ((z.dq s).pow 2))).congr_deriv
    simp only [Pi.add_apply,Pi.pow_apply]; ring
  have ip : IntervalIntegrable (fun s => z.p s^2) volume l r := (z.continuous_p.pow 2).intervalIntegrable ..
  have iq : IntervalIntegrable (fun s => z.q s^2) volume l r := (z.continuous_q.pow 2).intervalIntegrable ..
  have it : IntervalIntegrable (fun s => 2*(τ s*z.q s)) volume l r :=
    ((ct.mul z.continuous_q).const_mul 2).intervalIntegrable ..
  have balance := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc l r) => dX s) ((ip.add iq).add it)
  rw [intervalIntegral.integral_add (ip.add iq) it,intervalIntegral.integral_add ip iq,
    intervalIntegral.integral_const_mul] at balance
  simp only [X,pl,pr,ql,qr,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,sub_zero] at balance
  have sq : (∫ s in l..r,τ s^2) = (r-l)^3/12 := by
    have d3 (s : ℝ) : HasDerivAt (fun t => τ t^3/3) (τ s^2) s := by
      apply (((dτ s).pow 3).div_const 3).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d3 s)
      ((ct.pow 2).intervalIntegrable ..)]
    dsimp only [τ]; ring
  have cs := LowBending.interval_integral_mul_sq_le ct z.continuous_q lr.le
  rw [sq] at cs
  have sum : (∫ s in l..r,z.p s^2)+(∫ s in l..r,z.q s^2) = -2*(∫ s in l..r,τ s*z.q s) :=
    by linarith only [balance]
  rw [sum]
  linarith only [cs]

theorem return_normal_bound {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    (lr : l < r) (ql : z.q l = 0) (qr : z.q r = 0) :
    (r-l)^2 ≤ (∫ s in l..r,z.k s^2)*(∫ s in l..r,z.p s^2) := by
  have d (s : ℝ) : HasDerivAt (fun t => z.q t - t) (z.k s*z.p s) s := by
    apply ((z.dq s).sub (hasDerivAt_id' s)).congr_deriv
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s∈uIcc l r) => d s)
    ((z.continuous_k.mul z.continuous_p).intervalIntegrable ..)
  rw [ql,qr] at h
  have cs := LowBending.interval_integral_mul_sq_le z.continuous_k z.continuous_p lr.le
  rw [h] at cs
  linarith only [cs]

private theorem radius_algebra {P Q D : ℝ} (dp : 0 < D) (pn : 0 ≤ P)
    (mom : 3 * (P+Q)^2 ≤ D*Q) (normal : D ≤ (9 * π) * P) :
    0.0695^2 * D < Q ∧ P ≤ 2.71^2 * Q := by
  have p : D ≤ 28.28 * P :=
    normal.trans (mul_le_mul_of_nonneg_right (by linarith only [pi_lt_d4]) pn)
  have q : 0.0695^2 * D < Q := by
    have p' := mul_le_mul_of_nonneg_left p dp.le
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [mom,p',sq_nonneg (P+Q-0.04*D),sq_pos_of_pos dp]
  refine ⟨q,?_⟩
  have qp : 0 < Q := (show 0 < 0.0695^2 * D by positivity).trans q
  by_contra! large
  have sq := pow_le_pow_left₀ (show 0 ≤ 2.71^2 * Q + Q by positivity)
    (add_le_add_left large.le Q) 2
  linarith only [mom,mul_lt_mul_of_pos_right q qp,sq,sq_pos_of_pos qp]

theorem return_support_bounds {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    (lr : l < r) (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0)
    (cap : (r-l)*(∫ s in l..r,z.k s^2) ≤ 9*π) :
    0.0695^2 * (r-l)^3 < (∫ s in l..r,z.q s^2) ∧
      (∫ s in l..r,z.p s^2) ≤ 2.71^2 * (∫ s in l..r,z.q s^2) := by
  have pn : 0 ≤ ∫ s in l..r,z.p s^2 := intervalIntegral.integral_nonneg lr.le (fun s _ => sq_nonneg _)
  have mom := z.return_radius_bound lr pl ql pr qr
  have normal := z.return_normal_bound lr ql qr
  have dp := sub_pos.mpr lr
  apply radius_algebra (pow_pos dp 3) pn mom
  linarith only [mul_le_mul_of_nonneg_left normal dp.le,mul_le_mul_of_nonneg_right cap pn]

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.return_support_bounds
