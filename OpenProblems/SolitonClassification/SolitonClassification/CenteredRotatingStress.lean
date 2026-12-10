import SolitonClassification.CenteredBernoulliMarker

noncomputable section
open MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile
variable {L b:ℝ} (z:PeriodicSupportProfile 1 b L)

theorem centered_rotating_moments {l r:ℝ} (kl:z.k l=0) (kr:z.k r=0)
    (pl:z.p l=0) (ql:z.q l=0) (pr:z.p r=0) (qr:z.q r=0) :
    (∫s in l..r,z.force s*z.q s)=0 ∧ (∫s in l..r,z.force s^2)=(∫s in l..r,z.k s^2)/2 ∧
      (∫s in l..r,z.k s*z.force s)=r-l ∧
      (∫s in l..r,z.p s^2)=(∫s in l..r,z.force s^2)+b^2*(∫s in l..r,z.q s^2) := by
  have cf:Continuous z.force:=(continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  let S:=fun s=>z.v s*z.q s-z.k s^2*z.p s/2-z.k s
  have dS (s:ℝ) : HasDerivAt S (z.force s*z.q s) s := by
    apply ((((z.dv s).mul (z.dq s)).sub ((((z.dk s).pow 2).mul (z.dp s)).div_const 2)).sub (z.dk s)).congr_deriv
    simp only [force,Pi.pow_apply];ring
  have torque:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_:s∈Set.uIcc l r)=>dS s)
    ((cf.mul z.continuous_q).intervalIntegrable ..)
  simp only [S,pl,pr,ql,qr,kl,kr,mul_zero,zero_div,sub_zero] at torque
  let Y:=fun s=>z.k s^2*z.q s/2+z.v s*z.p s+b*S s
  have dY (s:ℝ) : HasDerivAt Y (z.k s^2/2-z.force s^2) s := by
    apply ((((((z.dk s).pow 2).mul (z.dq s)).div_const 2).add ((z.dv s).mul (z.dp s))).add
      ((dS s).const_mul b)).congr_deriv
    simp only [force,Pi.pow_apply];ring
  have dQ (s:ℝ) : HasDerivAt (fun x=>z.q x-b*z.p x) (1-z.k s*z.force s) s := by
    apply ((z.dq s).sub ((z.dp s).const_mul b)).congr_deriv
    dsimp only [force];ring
  have ik:IntervalIntegrable (fun s=>z.k s^2/2) volume l r:=((z.continuous_k.pow 2).div_const 2).intervalIntegrable ..
  have iF:IntervalIntegrable (fun s=>z.force s^2) volume l r:=(cf.pow 2).intervalIntegrable ..
  have ikF:IntervalIntegrable (fun s=>z.k s*z.force s) volume l r:=(z.continuous_k.mul cf).intervalIntegrable ..
  have eng:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_:s∈Set.uIcc l r)=>dY s)
    (((z.continuous_k.pow 2).div_const 2).sub (cf.pow 2) |>.intervalIntegrable l r)
  have len:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_:s∈Set.uIcc l r)=>dQ s)
    (continuous_const.sub (z.continuous_k.mul cf) |>.intervalIntegrable l r)
  simp only [Y,S,pl,pr,ql,qr,kl,kr,mul_zero,zero_div,sub_zero,add_zero] at eng len
  rw [intervalIntegral.integral_sub ik iF,intervalIntegral.integral_div] at eng
  rw [intervalIntegral.integral_sub intervalIntegrable_const ikF,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at len
  refine ⟨torque,by linarith only [eng],by linarith only [len],?_⟩
  have id (s:ℝ):z.p s^2=z.force s^2+b^2*z.q s^2+2*b*(z.force s*z.q s):=by dsimp only [force];ring
  have iq:IntervalIntegrable (fun s=>b^2*z.q s^2) volume l r:=((z.continuous_q.pow 2).const_mul _).intervalIntegrable ..
  have ix:IntervalIntegrable (fun s=>2*b*(z.force s*z.q s)) volume l r:=((cf.mul z.continuous_q).const_mul _).intervalIntegrable ..
  simp_rw [id]
  rw [intervalIntegral.integral_add (iF.add iq) ix,intervalIntegral.integral_add iF iq,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,torque,mul_zero,add_zero]

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_rotating_moments
