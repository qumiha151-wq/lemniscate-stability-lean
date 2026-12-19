import BernoulliFlow.AngleModes

/-! # The phase condition tests the curvature derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def higher (t : ℝ) := 0.97011*si 3 t+(-0.1165)*si 5 t+0.0098*si 7 t

@[fun_prop] theorem higher_c : Continuous higher := by unfold higher;fun_prop

theorem higher_norm : rms higher ≤ 0.691 := by
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq];unfold higher;simp only [sq];av_ring;norm_num

theorem higher_low (e : ℝ → ℝ) :
    av (fun t => low (sh e) t*higher t)=0 := by
  unfold low band higher;av_ring;norm_num

theorem higher_id {e : ℝ → ℝ} (c : Continuous e) :
    av (fun t => high (sh e) t*higher t)=av (fun t => e t*barA t)+1.19561*amp e := by
  unfold high
  simp only [sub_mul]
  rw [av_sub (by fun_prop) (by fun_prop),higher_low,sub_zero]
  unfold sh
  simp only [sub_mul]
  have j : av (fun t => si 1 t*higher t)=0 := by unfold higher;av_ring;norm_num
  rw [av_sub (by fun_prop) (by fun_prop),av_left,j,mul_zero,sub_zero]
  have a (t : ℝ) : e t*barA t=e t*higher t-2.39122*(e t*si 1 t) := by
    unfold barA higher;ring
  rw [av_eq a,av_sub (by fun_prop) (by fun_prop),av_sm]
  unfold amp fund;ring

theorem Deviation.amplitude {e h : ℝ → ℝ} (a : Deviation e h) :
    |amp e| ≤ 0.59*rms (high (sh e))+0.001*rms h := by
  have p := (r_cs (high_c (sh_c a.ec)) higher_c).trans
    (mul_le_mul_of_nonneg_left higher_norm (rn _))
  have i := abs_le.mp a.sine
  rw [higher_id a.ec,abs_le] at p
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,i.1,i.2,rn h,rn (high (sh e))]
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Deviation.amplitude
