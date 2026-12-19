import BernoulliFlow.DerivativeRule
import SolitonClassification.Turning.Parseval

/-! # Variance estimates on a period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning

theorem gap_one {f g : ℝ → ℝ} (p : Function.Periodic f tau) (d : ∀ x,HasDerivAt f (g x) x)
    (c : Continuous g) (m : av f=0) : rms f^2 ≤ rms g^2 := by
  have i := modes p d c 1 (by decide) (fun n a => by
    rw [abs_lt] at a
    have : n=0 := by omega
    subst n;exact orth.zero m)
  norm_num at i;exact i

theorem variance {f g : ℝ → ℝ} (p : Function.Periodic f tau) (d : ∀ x,HasDerivAt f (g x) x)
    (c : Continuous g) : rms f^2 ≤ rms g^2+(av f)^2 := by
  have u := cont d
  have i := gap_one (f:=fun x => f x-av f) (g:=g)
    (by intro x;dsimp only;rw [p]) (fun x => (d x).sub_const _)
    c (by rw [av_sub u continuous_const,av_c,sub_self])
  rw [r_sub u continuous_const,rsq (fun _ => av f),av_c,av_ms] at i
  linarith only [i]

theorem rms_scale (a : ℝ) (f : ℝ → ℝ) :
    rms (fun x => a*f x)^2=a^2*rms f^2 := by
  rw [rsq,rsq]
  simp only [mul_pow,av_sm]

theorem rms_weight {a f : ℝ → ℝ} (ca : Continuous a) (cf : Continuous f) {M : ℝ}
    (b : ∀ x, |a x| ≤ M) (p : 0≤M) :
    rms (fun x => a x*f x) ≤ M*rms f := by
  apply (sq_le_sq₀ (rn _) (mul_nonneg p (rn _))).mp
  rw [rsq,mul_pow,rsq,←av_sm]
  apply av_le (by fun_prop) (by fun_prop)
  intro x
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (b x) 2) (sq_nonneg (f x))

theorem rms_add {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    rms (fun x => f x+g x) ≤ rms f+rms g := by
  have i := r_tri cf cg.neg
  have r : rms (-g)=rms g := by
    apply (sq_eq_sq₀ (rn _) (rn _)).mp
    simp only [rsq,Pi.neg_apply,neg_sq]
  rw [r] at i
  simpa only [Pi.neg_apply,sub_neg_eq_add] using i

theorem rms_neg {f : ℝ → ℝ} : rms (fun x => -f x)=rms f := by
  apply (sq_eq_sq₀ (rn _) (rn _)).mp;simp only [rsq,neg_sq]

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.gap_one
#print axioms BernoulliFlow.Contraction.variance
#print axioms BernoulliFlow.Contraction.rms_scale
#print axioms BernoulliFlow.Contraction.rms_weight
#print axioms BernoulliFlow.Contraction.rms_add
