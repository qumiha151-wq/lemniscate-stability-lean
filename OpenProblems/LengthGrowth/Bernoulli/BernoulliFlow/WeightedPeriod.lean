import BernoulliFlow.PeriodicVariance

/-! # Moving-frame variables on the normalized circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning

namespace Bound

structure Frame where
  σ : ℝ
  sp : 0<σ
  sl : σ≤1
  u : ℝ → ℝ
  w : ℝ → ℝ
  h : ℝ → ℝ
  y : ℝ → ℝ
  g : ℝ → ℝ
  z : ℝ → ℝ
  e : ℝ → ℝ
  up : Function.Periodic u tau
  wp : Function.Periodic w tau
  hp : Function.Periodic h tau
  yp : Function.Periodic y tau
  zp : Function.Periodic z tau
  ep : Function.Periodic e tau
  du : ∀ t,HasDerivAt u (σ*r*w t) t
  dw : ∀ t,HasDerivAt w (σ*(-2*r*u t^3)) t
  dh : ∀ t,HasDerivAt h (σ*y t) t
  dy : ∀ t,HasDerivAt y (σ*g t) t
  dz : ∀ t,HasDerivAt z (σ*(vel (w t)*h t)) t
  de : ∀ t,HasDerivAt e (σ*h t) t
  cg : Continuous g
  law : ∀ t,w t^2=1-u t^4

namespace Frame
variable (a : Frame)

@[fun_prop] theorem cu : Continuous a.u := cont a.du
@[fun_prop] theorem cw : Continuous a.w := cont a.dw
@[fun_prop] theorem ch : Continuous a.h := cont a.dh
@[fun_prop] theorem cy : Continuous a.y := cont a.dy
@[fun_prop] theorem cz : Continuous a.z := cont a.dz
@[fun_prop] theorem ce : Continuous a.e := cont a.de
attribute [local fun_prop] cg

def flux (x : ℝ) := phi (a.u x) (a.w x) (a.y x) (a.h x) (a.z x) (a.e x)
def diff (x : ℝ) :=
  divergence (a.u x) (a.w x) (a.h x) (a.y x) (a.h x) (a.z x) (a.g x) (a.e x)

theorem flux_p : Function.Periodic a.flux tau := by
  intro x;rw [flux,flux,a.up,a.wp,a.yp,a.hp,a.zp,a.ep]

theorem flux_d (x : ℝ) : HasDerivAt a.flux (a.σ*a.diff x) x :=
  phi_d (a.du x) (a.dw x) (a.dy x) (a.dh x) (a.dz x) (a.de x)

set_option maxHeartbeats 7000000 in
@[fun_prop] theorem diff_c : Continuous a.diff := by
  unfold diff divergence vel fA dA fB dB fC dC fD dD fE dE fF dF fG dG fH dH fI dI fJ dJ fK dK fL dL fM dM fN dN
  fun_prop

theorem boundary : av a.diff=0 := by
  have j := av_int a.flux_p a.flux_d (a.diff_c.const_mul _)
  rw [av_sm] at j
  exact (mul_eq_zero.mp j).resolve_left a.sp.ne'

end Frame
end Bound

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.Frame.flux_d
#print axioms BernoulliFlow.Contraction.Bound.Frame.boundary
