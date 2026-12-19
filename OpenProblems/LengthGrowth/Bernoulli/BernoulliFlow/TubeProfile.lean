import BernoulliFlow.AngularGap
import BernoulliFlow.FrameEstimate

/-! # The normalized error, the auxiliary primitive and its mean -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

structure Tube where
  e : ℝ → ℝ
  h : ℝ → ℝ
  y : ℝ → ℝ
  g : ℝ → ℝ
  z : ℝ → ℝ
  dev : Deviation e h
  cap : rms h ≤ 0.32504
  jet : Jet h y g
  zp : Function.Periodic z tau
  zd : ∀ x, HasDerivAt z (D x*h x) x
  zm : av z=av (fun t => h t*K t)+rms h^2/2

def ratio := rho/0.835
theorem scaled : 0.9988 ≤ ratio ∧ ratio ≤ 1 := by
  unfold ratio;rw [le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)];constructor <;> linarith only [rho_bounds.1,rho_bounds.2]

theorem scale_pos : 0<ratio := by linarith only [scaled.1]

namespace Tube
variable (a : Tube)

@[fun_prop] theorem ce : Continuous a.e := a.dev.ec
@[fun_prop] theorem ch : Continuous a.h := a.dev.hc
@[fun_prop] theorem cy : Continuous a.y := cont a.jet.dv
@[fun_prop] theorem cg : Continuous a.g := a.jet.ca
@[fun_prop] theorem cz : Continuous a.z := cont a.zd

theorem avg_z : |av a.z| ≤ 0.45*rms a.h := by
  rw [a.zm,abs_le]
  have b := abs_le.mp (a.dev.mean_estimate a.cap)
  constructor <;> linarith only [b.1,b.2,mul_le_mul_of_nonneg_right a.cap (rn a.h),
    rn a.h,sq_nonneg (rms a.h)]

theorem norm_z : rms a.z ≤ 2.15*rms a.h := by
  have i := variance a.zp a.zd (by fun_prop)
  have l := rms_weight D_c a.ch D_bound (by norm_num)
  apply (sq_le_sq₀ (rn _) (by have := rn a.h;positivity)).mp
  have u := pow_le_pow_left₀ (abs_nonneg _) a.avg_z 2
  rw [sq_abs] at u
  linarith only [u,i,pow_le_pow_left₀ (rn _) l 2,sq_nonneg (rms a.h)]

def W (t : ℝ) := a.z t-3/4*D t*a.e t

theorem avg_W : |av a.W| ≤ 0.65*ratio*rms a.h := by
  have i := av_parts a.dev.ep K_p a.dev.ed K_d a.ch D_c
  rw [av_eq (g:=fun t => D t*a.e t) (fun t => mul_comm (a.e t) (D t))] at i
  unfold W
  rw [av_sub (by fun_prop) (by fun_prop),av_left,a.zm,abs_le]
  have b := abs_le.mp (a.dev.mean_estimate a.cap)
  constructor <;> linarith only [b.1,b.2,i,mul_le_mul_of_nonneg_right a.cap (rn a.h),
    mul_le_mul_of_nonneg_right scaled.1 (rn a.h),rn a.h,sq_nonneg (rms a.h)]

end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.avg_z
#print axioms BernoulliFlow.Contraction.Tube.norm_z
#print axioms BernoulliFlow.Contraction.Tube.avg_W
