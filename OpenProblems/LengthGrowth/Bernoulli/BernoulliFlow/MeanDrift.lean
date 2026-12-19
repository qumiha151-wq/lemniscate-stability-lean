import BernoulliFlow.BendingLimit

/-! # Comparison of the unique zero-mean tangential speeds -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def V (c : ForwardImmersion) (t x : ℝ) := av (drift c t)-drift c t x

theorem V_p (c : ForwardImmersion) (t : ℝ) : Function.Periodic (V c t) tau := by
  intro x;unfold V;rw [drift_p c t]

theorem V_d (c : ForwardImmersion) (t x : ℝ) :
    HasDerivAt (V c t) (dilation c t-κ c t x*forceN c t x) x := by
  apply ((drift_d c t x).const_sub _).congr_deriv;ring

@[fun_prop] theorem V_c (c : ForwardImmersion) (t : ℝ) : Continuous (V c t) := cont (V_d c t)

theorem V_m (c : ForwardImmersion) (t : ℝ) : av (V c t)=0 := by
  unfold V;rw [av_sub continuous_const (drift_fixed c t),av_c,sub_self]

theorem baseVm : av baseV=0 := by
  refine av_int (f:=fun x => 5/12*K x^2) (fun x => by dsimp only;rw [K_p]) ?_ baseVc
  intro x
  apply (((K_d x).pow 2).const_mul _).congr_deriv
  unfold baseV;push_cast;ring

theorem mean_to_sup {f g : Field} (p : ∀ t,Function.Periodic (f t) tau)
    (d : ∀ t x, HasDerivAt (f t) (g t x) x) (m : ∀ t, av (f t)=0)
    (a : Rapid c g) : Rapid c f := by
  obtain ⟨b,M,bp,mp,i⟩ := a
  refine ⟨b,M*π,bp,mul_pos mp pi_pos,?_⟩
  filter_upwards [i] with t u
  intro x
  have j := av_abs (continuous_const (y:=f t x) |>.fun_sub (cont (d t)))
    (fun z => circle_range (p t) (d t) u z x)
  rw [av_sub continuous_const (cont (d t)),av_c,m,sub_zero] at j
  rwa [mul_right_comm]

theorem Inside.compare_V (a : Inside c s) :
    Compare c (V c) (ref c baseV) := by
  refine ⟨?_,translated_bound baseVc baseVp _⟩
  have i := a.compare_dilation.sub (a.compare_κ.mul a.compare_force)
  apply mean_to_sup (g:=fun t x => (dilation c t-κ c t x*forceN c t x)-
    (baseRate-ref c K t x*ref c baseF t x)) _ _ _ i.err
  · intro t x;dsimp only;unfold ref;rw [V_p c t,add_sub_right_comm,baseVp]
  · intro t x;exact (V_d c t x).sub (ref_d c baseVd t x)
  · intro t;rw [av_sub (V_c c t) (ref_c c baseVc t),ref_avg c baseVp,V_m,baseVm,sub_zero]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.compare_V
#print axioms BernoulliFlow.Evolution.mean_to_sup
