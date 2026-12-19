import BernoulliFlow.AngleComparison

/-! # Closure and phase constrain the first harmonics -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

theorem av_dom {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (a : ∀ t, |f t|≤g t) : |av f|≤av g := by
  have i := av_le cf cg (fun t => (le_abs_self _).trans (a t))
  have j := av_le cf.neg cg (fun t => (neg_le_abs _).trans (a t))
  rw [show -f=(fun t => -f t) by rfl,av_neg] at j
  exact abs_le.mpr ⟨by linarith only [j],i⟩

structure Deviation (e h : ℝ → ℝ) : Prop where
  ep : Function.Periodic e tau
  ed : ∀ x,HasDerivAt e (h x) x
  hc : Continuous h
  em : av e=0
  cosZero : av (fun t => cos (B t+e t))=0
  phase : av (fun t => h t*D t)=0

namespace Deviation
variable {e h : ℝ → ℝ} (a : Deviation e h)
include a

theorem ec : Continuous e := cont a.ed
theorem hp : Function.Periodic h tau := period_d a.ep a.ed
theorem gap : rms e ≤ rms h :=
  (sq_le_sq₀ (rn _) (rn _)).mp (gap_one a.ep a.ed a.hc a.em)

theorem cosine :
    |av (fun t => e t*sin (B t))| ≤ 1/2*rms e^2 := by
  have c := a.ec
  have i := av_dom (by fun_prop) (by fun_prop) (fun t => cos_second (B t) (e t))
  rw [av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),
    a.cosZero,B_closed.x,sub_zero,zero_add,av_sm,←rsq] at i
  simpa only [mul_comm] using i

theorem force :
    |av (fun t => e t*Turning.slope t)| ≤ 0.104*rms e+1.092*rms e^2 := by
  have c := a.ec
  have i := (r_cs c (g:=fun t => Turning.slope t+2.184*sin (B t)) (by fun_prop)).trans
    (mul_le_mul_of_nonneg_left angle_linear (rn _))
  simp only [mul_add] at i
  rw [av_add (by fun_prop) (by fun_prop),av_right] at i
  rw [abs_le] at i ⊢
  have j := abs_le.mp a.cosine
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

theorem curve_mean :
    |av (fun t => h t*K t)| ≤ 0.126*rms h+0.104*rms e+1.092*rms e^2 := by
  have c := a.hc
  have i := (r_cs c (K_c.fun_sub wave_c)).trans
    (mul_le_mul_of_nonneg_left curve_bound (rn _))
  simp only [mul_sub] at i
  rw [av_sub (by fun_prop) (by fun_prop)] at i
  have p := av_parts a.ep wave_p a.ed wave_d c slope_c
  rw [abs_le] at i ⊢
  have j := abs_le.mp a.force
  constructor <;> linarith only [i.1,i.2,j.1,j.2,p]

theorem sine :
    |av (fun t => e t*barA t)| ≤ 0.00072*rms h := by
  have c := a.hc
  have i := (r_cs c velocity_c).trans
    (mul_le_mul_of_nonneg_left approximation_D.le (rn _))
  unfold velocity at i
  simp only [mul_sub] at i
  rw [av_sub (by fun_prop) (by fun_prop),a.phase,zero_sub] at i
  have p := av_parts a.ep (period_d barK_p barK_d) a.ed barD_d c barA_c
  rw [←neg_eq_iff_add_eq_zero.mpr p,mul_comm]
  exact i
end Deviation
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Deviation.force
#print axioms BernoulliFlow.Contraction.Deviation.curve_mean
#print axioms BernoulliFlow.Contraction.Deviation.sine
