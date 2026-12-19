import BernoulliFlow.PeriodicVariance
import BernoulliFlow.EntryFlow

/-! # The oscillator and an elementary length enclosure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning

open Entry

theorem D_eq (x : ℝ) : D x=rho^2*BernoulliGeometry.slope (BernoulliGeometry.angle (rho*x)) := rfl
theorem D_p : Function.Periodic D tau := period_d K_p K_d

theorem first_integral (x : ℝ) : D x^2+K x^4/9=9*rho^4 := by
  let f (t : ℝ) := D t^2+K t^4/9
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((D_d t).pow 2).add (((K_d t).pow 4).div_const 9)).congr_deriv
    push_cast;ring
  have k := is_const_of_deriv_eq_zero (f:=f) (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x 0
  change f x=_
  rw [k]
  unfold f
  rw [D_eq,K_eq]
  simp [BernoulliGeometry.slope];ring

theorem fourth :
    av (fun t => K t^4) = 27*rho^4 ∧ rms D^2=6*rho^4 := by
  have i := av_parts K_p D_p K_d D_d D_c (by fun_prop)
  have e (x : ℝ) : K x*(-2/9*K x^3)= -2/9*K x^4 := by ring
  rw [av_eq e,av_sm,show av (fun t => D t*D t)=rms D^2 by rw [rsq];simp only [sq]] at i
  have u (x : ℝ) : D x^2+(1/9)*K x^4=9*rho^4 := by linarith only [first_integral x]
  have p := av_eq u
  rw [av_add (by fun_prop) (by fun_prop),av_sm,←rsq,av_c] at p
  constructor <;> linarith only [p,i]

theorem barD_bound : 1.7063 ≤ rms barD ∧ rms barD ≤ 1.7064 := by
  constructor
  · apply (sq_le_sq₀ (by norm_num) (rn _)).mp
    rw [rsq];unfold barD;simp only [sq];av_ring;norm_num
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq];unfold barD;simp only [sq];av_ring;norm_num

theorem D_close : 1.7055 ≤ rms D ∧ rms D ≤ 1.7072 := by
  have a := r_tri D_c velocity_c
  have b := r_tri barD_c velocity_c.neg
  rw [show (fun t => D t-velocity t)=barD by funext t;unfold velocity;ring] at a
  rw [show (fun t => barD t-(-velocity) t)=D by
    funext t;rw [Pi.neg_apply,velocity];ring] at b
  change rms D ≤ rms barD+rms (fun x => -velocity x) at b
  rw [rms_neg] at b
  constructor <;> linarith only [a,b,approximation_D,barD_bound.1,barD_bound.2]

theorem rho_bounds : 0.834 ≤ rho ∧ rho ≤ 0.835 := by
  constructor
  · by_contra! h
    linarith only [fourth.2,pow_le_pow_left₀ rho_pos.le h.le 4,
      pow_le_pow_left₀ (by norm_num) D_close.1 2]
  by_contra! h
  linarith only [fourth.2,pow_le_pow_left₀ (by norm_num) h.le 4,
    pow_le_pow_left₀ (rn _) D_close.2 2]

theorem K_bound (x : ℝ) : |K x| ≤ 2.51 := by
  have i := K_eq x
  have a : |sin (BernoulliGeometry.angle (rho*x))| ≤ BernoulliGeometry.root (BernoulliGeometry.angle (rho*x)) :=
    (abs_sin_le_one _).trans (root_ge _)
  rw [i,abs_mul,abs_of_pos rho_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_div,
    abs_of_pos (BernoulliGeometry.root_pos _)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_one (BernoulliGeometry.root_pos _)).mpr a)
    rho_pos.le,rho_bounds.2]

theorem D_bound (x : ℝ) : |D x| ≤ 2.1 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  linarith only [first_integral x,pow_le_pow_left₀ rho_pos.le rho_bounds.2 4,
    pow_nonneg (sq_nonneg (K x)) 2]

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.first_integral
#print axioms BernoulliFlow.Contraction.fourth
#print axioms BernoulliFlow.Contraction.rho_bounds
#print axioms BernoulliFlow.Contraction.K_bound
#print axioms BernoulliFlow.Contraction.D_bound
