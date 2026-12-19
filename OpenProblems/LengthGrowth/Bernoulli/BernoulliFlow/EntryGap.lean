import BernoulliFlow.EntryModes

/-! # Spectral estimate with a single exceptional mode -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

def fund (f : ℝ → ℝ) := av (fun t => f t*si 1 t)

theorem sine_gap {f g : ℝ → ℝ} (m : Modes f) (p : Function.Periodic f tau)
    (d : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) :
    9*rms f^2 ≤ rms g^2+16*fund f^2 := by
  let x := 2*fund f
  let u (t : ℝ) := f t-x*si 1 t
  let w (t : ℝ) := g t-x*co 1 t
  have cf := cont d
  have cu : Continuous u := by unfold u;fun_prop
  have cw : Continuous w := by unfold w;fun_prop
  have pu : Function.Periodic u tau := by intro t;unfold u;rw [p,si_p]
  have du (t : ℝ) : HasDerivAt u (w t) t := by
    apply ((d t).sub ((si_d 1 t).const_mul x)).congr_deriv
    unfold w;push_cast;ring
  have z : av u = 0 := by
    unfold u
    rw [av_sub cf (by fun_prop),av_sm,m.mean,av_si];ring
  have l : orth u 1 := by
    unfold orth u
    simp (disch := fun_prop) only [sub_mul,av_sub,av_left,m.cosine,av_sc,av_ss]
    unfold x fund
    norm_num
    ring
  have j : orth u 2 := by
    unfold orth u
    simp (disch := fun_prop) only [sub_mul,av_sub,av_left,m.two.1,m.two.2,av_sc,av_ss]
    norm_num
  have r := gap_three pu du cw z l j
  have s := av_parts p (co_p 1) d (co_d 1) c (by fun_prop)
  have b : av (fun t => g t*co 1 t)=fund f := by
    rw [av_right] at s
    norm_num at s
    unfold fund
    linarith only [s]
  have a : rms u^2=rms f^2-2*fund f^2 := by
    rw [show u=(fun t => f t-x*si 1 t) by rfl,r_sub cf (by fun_prop),av_right,
      rsq (fun t => x*si 1 t)]
    simp only [sq]
    rw [av_left,av_right,av_ss]
    unfold x fund;norm_num;ring
  have e : rms w^2=rms g^2-2*fund f^2 := by
    unfold w
    rw [r_sub c (by fun_prop),av_right,b,rsq (fun t => x*co 1 t)]
    simp only [sq]
    rw [av_left,av_right,av_cc]
    unfold x;norm_num;ring
  linarith only [a,e,r]

theorem D_budget : rms D^2 ≤ 2*rms K^2 := by
  have a := av_parts K_p (period_d K_p K_d) K_d D_d D_c (by fun_prop)
  have e : av (fun t => D t*D t)=rms D^2 := by rw [rsq];simp only [sq]
  have l (t : ℝ) : -(K t*(-2/9*K t^3))≤2*K t^2 := by
    have b := sq_le_sq.mpr (by simpa using K_bound t : |K t| ≤ |(3:ℝ)|)
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (K t))]
  have i := av_le (f:=fun t => -(K t*(-2/9*K t^3))) (g:=fun t => 2*K t^2)
    (by fun_prop) (by fun_prop) l
  rw [av_neg,av_sm,←rsq] at i
  linarith only [a,e,i]

theorem K_lower : 1.11 ≤ fund K := by
  have a := sine_gap K_modes K_p K_d D_c
  have b : 0≤fund K := K_principal
  by_contra! h
  linarith only [a,D_budget,K_budget.1,pow_le_pow_left₀ b h.le 2]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.sine_gap
#print axioms BernoulliFlow.Entry.D_budget
#print axioms BernoulliFlow.Entry.K_lower
