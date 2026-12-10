import SolitonClassification.AlignedTurning

noncomputable section
open MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile
variable {L:ℝ} (z:PeriodicSupportProfile 1 0 L)

/-- On a normalized pure dilation arc from center to center, the squared
force is exactly half the squared curvature; the integral of kF is length. -/
theorem centered_leaf_stress {l r:ℝ} (pl:z.p l=0) (ql:z.q l=0) (pr:z.p r=0) (qr:z.q r=0) :
    (∫s in l..r,z.force s^2)=(∫s in l..r,z.k s^2)/2 ∧ (∫s in l..r,z.k s*z.force s)=r-l := by
  have cf:Continuous z.force:=(continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  let Y:=fun s=>z.k s^2*z.q s/2+z.v s*z.p s
  have dY (s:ℝ) : HasDerivAt Y (z.k s^2/2-z.force s^2) s := by
    apply (((((z.dk s).pow 2).mul (z.dq s)).div_const 2).add ((z.dv s).mul (z.dp s))).congr_deriv
    simp only [force,Pi.pow_apply];ring
  have dQ (s:ℝ) : HasDerivAt z.q (1-z.k s*z.force s) s := by
    apply (z.dq s).congr_deriv
    dsimp only [force];ring
  have ik:IntervalIntegrable (fun s=>z.k s^2/2) volume l r:=((z.continuous_k.pow 2).div_const 2).intervalIntegrable .. 
  have iF:IntervalIntegrable (fun s=>z.force s^2) volume l r:=(cf.pow 2).intervalIntegrable ..
  have ikF:IntervalIntegrable (fun s=>z.k s*z.force s) volume l r:=(z.continuous_k.mul cf).intervalIntegrable ..
  have eng:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s∈Set.uIcc l r)=>dY s)
    (((z.continuous_k.pow 2).div_const 2).sub (cf.pow 2) |>.intervalIntegrable l r)
  have len:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s∈Set.uIcc l r)=>dQ s)
    (continuous_const.sub (z.continuous_k.mul cf) |>.intervalIntegrable l r)
  simp only [Y,pl,ql,pr,qr,mul_zero,zero_div,add_zero,sub_zero] at eng
  rw [intervalIntegral.integral_sub ik iF,
    intervalIntegral.integral_div] at eng
  rw [intervalIntegral.integral_sub intervalIntegrable_const ikF,intervalIntegral.integral_const,
    smul_eq_mul,mul_one,qr,ql,sub_zero] at len
  exact ⟨by linarith only [eng],by linarith only [len]⟩

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_leaf_stress
