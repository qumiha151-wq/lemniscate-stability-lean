import BernoulliFlow.DirectionLimit
import BernoulliFlow.Damping

/-! # Convergence about the original origin in the ambient plane -/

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

def Oriented (c : ForwardImmersion) (b : ℝ) (u : ℂ) :=
  TendstoUniformly (dir c) (fun x => u*modelT (x+b)) atTop

variable {b : ℝ} {u : ℂ}

theorem Aligned.pos_zero (h : Aligned c b) (a : Inside c s) (k : Oriented c b u) :
    Tendsto (fun t => pos c t 0) atTop (𝓝 (u*modelX b)) := by
  have l := TendstoUniformly.tendsto_at k 0
  rw [zero_add] at l
  have j := h.velocity a l
  apply damped a (v:=fun t => velocityN c t 0) (fun t ht => pos_time c a.flow ht 0)
  suffices (-baseF b) • (Complex.I*(u*modelT b))+baseV b • (u*modelT b)=
      baseRate • (u*modelX b) by rwa [this] at j
  rw [Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_neg,
    mul_left_comm (baseRate:ℂ),←model_balance]
  ring

theorem Aligned.position (h : Aligned c b) (a : Inside c s) (k : Oriented c b u) :
    TendstoUniformly (pos c) (fun x => u*modelX (x+b)) atTop := by
  let f (t x : ℝ) := pos c t x-u*modelX (x+b)
  let g (t x : ℝ) := dir c t x-u*modelT (x+b)
  have p (t : ℝ) : Function.Periodic (f t) tau := by
    intro x;unfold f;rw [pos_p c t,add_right_comm,x_period]
  have d (t x : ℝ) : HasDerivAt (f t) (g t x) x :=
    (pos_space c t x).sub ((aligned_modelX b x).const_mul u)
  have z : Tendsto (fun t => f t 0) atTop (𝓝 0) := by
    simpa only [f,zero_add,sub_self] using (h.pos_zero a k).sub_const (u*modelX b)
  have r := periodic_uniform p d (by
    intro ε ep
    filter_upwards [Metric.tendstoUniformly_iff.mp k ε ep] with t i
    intro x
    have j := i x
    rwa [dist_comm,dist_eq_norm] at j) z
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformly_iff.mp r ε ep] with t i
  intro x
  rw [dist_comm,dist_eq_norm]
  have l := i x
  rwa [dist_zero_left] at l
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Aligned.pos_zero
#print axioms BernoulliFlow.Evolution.Aligned.position
