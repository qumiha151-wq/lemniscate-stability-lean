import SolitonClassification.TurnBandPhysical

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.PeriodicSupportProfile

/-- The two stress derivatives work without normalizing the angular
or the dilation coefficient. Only zero endpoint markers are used. -/
theorem return_rotation_moments {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    (ha : 0 < a) (kl : z.k l = 0) (kr : z.k r = 0)
    (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0) :
    (∫ s in l..r,z.force s * z.q s) = 0 ∧
    (∫ s in l..r,z.force s ^ 2) = a * (∫ s in l..r,z.k s ^ 2) / 2 ∧
    (∫ s in l..r,z.force s * z.k s) = a * (r-l) ∧
    b/a * (∫ s in l..r,z.q s ^ 2) = ∫ s in l..r,(-z.p s) * z.q s := by
  have cf : Continuous z.force := (continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  let S := fun s => z.v s * z.q s - z.k s ^ 2 * z.p s / 2 - z.k s
  have dS (s : ℝ) : HasDerivAt S (z.force s * z.q s) s := by
    apply ((((z.dv s).mul (z.dq s)).sub ((((z.dk s).pow 2).mul (z.dp s)).div_const 2)).sub
      (z.dk s)).congr_deriv
    simp only [force,Pi.pow_apply]; ring
  let Y := fun s => a * (z.k s ^ 2 * z.q s / 2 + z.v s * z.p s) + b*S s
  have dY (s : ℝ) : HasDerivAt Y (a * z.k s ^ 2 / 2 - z.force s ^ 2) s := by
    apply (((((((z.dk s).pow 2).mul (z.dq s)).div_const 2).add ((z.dv s).mul
      (z.dp s))).const_mul a).add ((dS s).const_mul b)).congr_deriv
    simp only [force,Pi.pow_apply]; ring
  have dQ (s : ℝ) : HasDerivAt (fun x => a*z.q x-b*z.p x) (a-z.force s*z.k s) s := by
    apply (((z.dq s).const_mul a).sub ((z.dp s).const_mul b)).congr_deriv
    dsimp only [force]; ring
  have ik : IntervalIntegrable (fun s => a*z.k s^2/2) volume l r :=
    (((z.continuous_k.pow 2).const_mul a).div_const 2).intervalIntegrable ..
  have iF : IntervalIntegrable (fun s => z.force s^2) volume l r := (cf.pow 2).intervalIntegrable ..
  have iFk : IntervalIntegrable (fun s => z.force s*z.k s) volume l r :=
    (cf.mul z.continuous_k).intervalIntegrable ..
  have torque := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_:s∈uIcc l r) => dS s) ((cf.mul z.continuous_q).intervalIntegrable ..)
  have eng := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_:s∈uIcc l r) => dY s) (ik.sub iF)
  have len := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_:s∈uIcc l r) => dQ s) (intervalIntegrable_const.sub iFk)
  simp only [Y,S,pl,pr,ql,qr,kl,kr,mul_zero,zero_div,sub_zero,add_zero] at torque eng len
  rw [intervalIntegral.integral_sub ik iF,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul] at eng
  rw [intervalIntegral.integral_sub intervalIntegrable_const iFk,intervalIntegral.integral_const,
    smul_eq_mul] at len
  refine ⟨torque,by linarith only [eng],by linarith only [len],?_⟩
  have eq (s : ℝ) : z.force s*z.q s = a*((-z.p s)*z.q s) - b*z.q s^2 := by
    dsimp only [force]; ring
  have ipq : IntervalIntegrable (fun s => a*((-z.p s)*z.q s)) volume l r :=
    ((z.continuous_p.neg.mul z.continuous_q).const_mul a).intervalIntegrable ..
  have iqq : IntervalIntegrable (fun s => b*z.q s^2) volume l r :=
    ((z.continuous_q.pow 2).const_mul b).intervalIntegrable ..
  simp_rw [eq] at torque
  rw [intervalIntegral.integral_sub ipq iqq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at torque
  rw [div_mul_eq_mul_div,div_eq_iff ha.ne']
  linarith only [torque]

theorem return_scale_bound {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    (ha : 0 < a) (lr : l < r) (kl : z.k l = 0) (kr : z.k r = 0)
    (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0) :
    a*(r-l)^4 ≤ ((r-l)*(∫s in l..r,z.k s^2))^2 / 2 := by
  obtain ⟨_,eng,len,_⟩ := z.return_rotation_moments ha kl kr pl ql pr qr
  have cf : Continuous z.force := (continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  have cs := LowBending.interval_integral_mul_sq_le cf z.continuous_k lr.le
  rw [eng,len] at cs
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg (r-l))]

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.return_rotation_moments
#print axioms ClosedSimilarity.PeriodicSupportProfile.return_scale_bound
