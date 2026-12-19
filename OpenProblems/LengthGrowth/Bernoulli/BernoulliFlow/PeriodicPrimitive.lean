import BernoulliFlow.Distance

/-! # Constructing the mean-zero primitive for a minimizing translate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def primitive (f : ℝ → ℝ) := center (fun x => ∫ t in (0:ℝ)..x,f t)

theorem primitive_d {f : ℝ → ℝ} (c : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).sub_const _

theorem primitive_p {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f tau)
    (m : av f=0) : Function.Periodic (primitive f) tau := by
  apply center_p
  intro t
  have i := p.intervalIntegral_add_eq t 0
  rw [zero_add,av_def,m,mul_zero] at i
  dsimp only
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 t)
    (c.intervalIntegrable t (t+tau)),i,add_zero]

theorem primitive_m {f : ℝ → ℝ} (c : Continuous f) : av (primitive f)=0 := by
  apply center_m
  exact cont (u:=f) (fun x => intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 x) (c.stronglyMeasurableAtFilter _ _) c.continuousAt)

def offset (h : ℝ → ℝ) (x : ℝ) :=
  primitive (fun t => D t*h t) x+(av (fun t => h t*K t)+rms h^2/2)

theorem offset_d {e h : ℝ → ℝ} (a : Deviation e h) (x : ℝ) :
    HasDerivAt (offset h) (D x*h x) x :=
  (primitive_d (D_c.fun_mul a.hc) x).add_const _

theorem offset_p {e h : ℝ → ℝ} (a : Deviation e h) :
    Function.Periodic (offset h) tau := by
  have i := primitive_p (D_c.fun_mul a.hc) (D_p.mul a.hp)
    ((av_eq (fun t => mul_comm (D t) (h t))).trans a.phase)
  intro x;unfold offset;rw [i]

theorem offset_m {h : ℝ → ℝ} (c : Continuous h) :
    av (offset h)=av (fun t => h t*K t)+rms h^2/2 := by
  have k := D_c.fun_mul c
  unfold offset
  rw [av_add (cont (primitive_d k)) continuous_const,av_c,primitive_m k,zero_add]
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.primitive_d
#print axioms BernoulliFlow.Contraction.primitive_p
#print axioms BernoulliFlow.Contraction.primitive_m
#print axioms BernoulliFlow.Contraction.offset_p
