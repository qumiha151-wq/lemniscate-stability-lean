import BernoulliFlow.LossRate

/-! # The periodic integration by parts behind dissipation -/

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

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

@[fun_prop] theorem forceN₂_c (t : ℝ) : Continuous (forceN₂ c t) :=
  (((arcDerivative_smooth (smooth c t) (reg c t)
    (arcDerivative_smooth (smooth c t) (reg c t) (force_smooth (smooth c t)
      (reg c t)))).continuous.comp (cont (point_d c t))).const_mul _)

theorem pairing (t : ℝ) {h v g w : ℝ → ℝ}
    (j : Jet h v g) (pw : Function.Periodic w tau) (mw : av w=0)
    (dw : ∀ x,HasDerivAt w (κ c t x*v x) x) :
    av (fun x => h x*forcing c t x)=
      -av (fun x => (g x+κ c t x*w x)*forceN c t x) := by
  have cv := j.cv
  have cg := j.ca
  have ch := j.ck
  have cw := cont dw
  have cd := drift_fixed c t
  have i := av_parts j.pk (period_d (forceN_p c t) (forceN_d c t)) j.dk
    (forceN₁_d c t) cv (forceN₂_c c t)
  have l := av_parts j.pv (forceN_p c t) j.dv (forceN_d c t) cg (forceN₁_c c t)
  have m := av_parts j.pk ((drift_p c t).mul (κ_p c t)) j.dk
    (fun x => (drift_d c t x).mul (κ_d c t x)) cv (by fun_prop)
  have b := av_parts pw (drift_p c t) dw (drift_d c t) (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply] at m
  rw [av_eq (fun x => show v x*(drift c t x*κ c t x)=κ c t x*v x*drift c t x by ring)] at m
  simp only [mul_sub] at b
  rw [av_sub (by fun_prop) (by fun_prop),av_ms,mw,
    av_eq (fun x => show w x*(κ c t x*forceN c t x)=κ c t x*w x*forceN c t x by ring)] at b
  simp only [forcing,mul_sub,mul_neg,add_mul]
  rw [av_sub (by fun_prop) (by fun_prop),av_neg,av_add (by fun_prop) (by fun_prop)]
  linarith only [i,l,m,b]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.pairing
