import BernoulliFlow.PhaseMode

/-! # A strengthened Poincaré inequality in the Bernoulli tube -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

theorem angular_step {x b d H R : ℝ}
    (m : 4*H^2-1.5*(x^2+b^2)+5*d^2 ≤ R^2)
    (s : |b| ≤ 0.59*d+0.001*R) (p : 1.18487*|x| ≤ 0.61*d+0.104*H+1.092*H^2)
    (nh : 0≤H) (nr : 0≤R) (h : H ≤ R) (r : R ≤ 0.32504) :
    H ≤ 0.51*R := by
  have u : 1.5*b^2 ≤ 1.05*d^2+0.000003*R^2 := by
    have i := pow_le_pow_left₀ (abs_nonneg _) s 2
    rw [sq_abs] at i
    linarith only [i,sq_nonneg (0.59*d-0.001*R),sq_nonneg d]
  have v (z : ℝ) (a : 0.104+1.092*H ≤ z) :
      1.5*(1.18487^2)*x^2 ≤ 1.5*3*(0.61*d)^2+2.25*(z*H)^2 := by
    have k : 1.18487*|x| ≤ 0.61*d+z*H := by
      linarith only [p,mul_le_mul_of_nonneg_right a nh]
    have i := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) k 2
    rw [mul_pow,sq_abs] at i
    linarith only [i,sq_nonneg (2*(0.61*d)-z*H)]
  have j : H ≤ 0.53*R := by
    apply (sq_le_sq₀ nh (by positivity)).mp
    have i := v 0.459 (by linarith only [h,r])
    linarith only [m,u,i,sq_nonneg d,sq_nonneg R]
  apply (sq_le_sq₀ nh (by positivity)).mp
  have i := v 0.293 (by linarith only [j,r])
  linarith only [m,u,i,sq_nonneg d,sq_nonneg R]

theorem Deviation.improved {e h : ℝ → ℝ} (a : Deviation e h) (b : rms h ≤ 0.32504) :
    rms e ≤ 0.51*rms h :=
  angular_step a.mass a.amplitude a.projected (rn _) (rn _) a.gap b

theorem Deviation.mean_estimate {e h : ℝ → ℝ} (a : Deviation e h) (b : rms h ≤ 0.32504) :
    |av (fun t => h t*K t)| ≤ 0.278*rms h := by
  have k := a.improved b
  linarith only [a.curve_mean,k,pow_le_pow_left₀ (rn _) k 2,
    mul_le_mul_of_nonneg_right b (rn h),rn h]
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Deviation.improved
#print axioms BernoulliFlow.Contraction.Deviation.mean_estimate
