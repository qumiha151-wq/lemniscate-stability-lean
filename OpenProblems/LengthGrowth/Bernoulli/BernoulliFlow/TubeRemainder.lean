import BernoulliFlow.TubeWeights

/-! # Lower order terms at a point of low dissipation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

namespace Tube
variable {a : Tube} {M : ℝ} (b : ∀ t, |a.h t| ≤ M)
include b

theorem mixed :
    av (fun t => a.N t*a.h t*a.z t) ≤ (8.37+1.58*M)*2.15*rms a.h^2 := by
  have n := (abs_nonneg _).trans (b 0)
  have u := rms_weight a.cN a.ch (N_bound b) (by positivity)
  have v := r_cs (a.cN.fun_mul a.ch) a.cz
  have k := mul_le_mul u a.norm_z (rn _) (mul_nonneg (by positivity) (rn _))
  linarith only [(abs_le.mp v).2,k]

theorem U_lower :
    (-(1.83+2.2*M)-(8.37+1.58*M)*2.15-(2.51+M)^2/4*2.15^2)*rms a.h^2 ≤ av a.U := by
  have i := av_le (f:=fun t => -(1.83+2.2*M)*a.h t^2)
    (g:=fun t => a.J t*a.h t^2) (by fun_prop) (by fun_prop)
    (fun t => mul_le_mul_of_nonneg_right (J_lower b t) (sq_nonneg _))
  have j := av_le (f:=fun t => a.k t^2/4*a.z t^2)
    (g:=fun t => (2.51+M)^2/4*a.z t^2) (by fun_prop) (by fun_prop) (fun t => by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have p := pow_le_pow_left₀ (abs_nonneg _) (k_bound b t) 2
      rw [sq_abs] at p
      linarith only [p])
  rw [av_sm,←rsq] at i j
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rn _) a.norm_z 2)
    (show 0 ≤ (2.51+M)^2/4 by positivity)
  unfold U
  rw [av_sub (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop)]
  linarith only [i,j,l,mixed b]

theorem C_upper (p : a.Q ≤ 0.029*rms a.h^2) :
    rms a.C ≤ (5.25+1.13*M)*rms a.h := by
  have n := (abs_nonneg _).trans (b 0)
  apply (sq_le_sq₀ (rn _) (mul_nonneg (by positivity) (rn _))).mp
  unfold Q at p
  linarith only [p,U_lower b,sq_nonneg (rms a.h),
    mul_nonneg n (sq_nonneg (rms a.h)),sq_nonneg (M*rms a.h)]

theorem g_upper (p : a.Q ≤ 0.029*rms a.h^2) :
    rms a.g ≤ (16+6*M+M^2/2)*rms a.h := by
  have n := (abs_nonneg _).trans (b 0)
  have r := rn a.h
  have i := rms_weight a.cL a.ch (L_bound b) (by positivity)
  have j := rms_weight a.ck a.cz (k_bound b) (by positivity)
  have l := rms_add a.cC ((a.ck.fun_mul a.cz).div_const 2)
  rw [rms_div _ (by norm_num)] at l
  have u := r_tri (a.cC.fun_add ((a.ck.fun_mul a.cz).div_const 2)) (a.cL.fun_mul a.ch)
  rw [show (fun t => a.C t+a.k t*a.z t/2-a.L t*a.h t)=a.g by funext t;unfold C;ring] at u
  have cc := C_upper b p
  linarith only [u,l,i,j,cc,
    mul_le_mul_of_nonneg_left a.norm_z (show 0 ≤ 2.51+M by positivity),r,mul_nonneg n r]
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.U_lower
#print axioms BernoulliFlow.Contraction.Tube.g_upper
