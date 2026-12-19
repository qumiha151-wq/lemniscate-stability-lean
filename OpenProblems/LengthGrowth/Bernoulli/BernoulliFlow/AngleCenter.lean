import BernoulliFlow.LobeScale

/-! # A centered reference tangent angle without a branch of argument -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning

open Entry

def center (f : ℝ → ℝ) (x : ℝ) := f x-av f

theorem center_m {f : ℝ → ℝ} (a : Continuous f) : av (center f)=0 := by
  unfold center;rw [av_sub a continuous_const,av_c,sub_self]

theorem center_p {f : ℝ → ℝ} (a : Function.Periodic f tau) :
    Function.Periodic (center f) tau := by intro x;rw [center,center,a]

theorem center_closed {f k : ℝ → ℝ} (a : ClosedAngle f k) : ClosedAngle (center f) k := by
  have c := cont a.d
  refine ⟨center_p a.p,fun x => (a.d x).sub_const _,a.c,?_,?_⟩
  · simp only [center,cos_sub]
    rw [av_add (by fun_prop) (by fun_prop),av_ms,av_ms,a.x,a.y];ring
  simp only [center,sin_sub]
  rw [av_sub (by fun_prop) (by fun_prop),av_ms,av_ms,a.x,a.y];ring

theorem zero_turn (C : ClosedUnitFrenetCurve) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=tau*av (Physical.k C) := by
  rw [C.positionCurvature_eq,←av_def]
  unfold Physical.k
  rw [intervalIntegral.integral_const_mul,Physical.remeasure,mul_inv_cancel_left₀
    (Physical.positive C).ne']

def B := center (Physical.turn Minimum.lemniscate)
theorem B_closed : ClosedAngle B K := by
  apply center_closed (Physical.closed _ _)
  rw [zero_turn,show Physical.k Minimum.lemniscate=K by rfl,K_modes.mean,mul_zero]

theorem B_d (x : ℝ) : HasDerivAt B (K x) x := B_closed.d x
theorem B_p : Function.Periodic B tau := B_closed.p
theorem B_m : av B=0 := center_m (cont (Physical.turn_d _))
@[fun_prop] theorem B_c : Continuous B := cont B_d

def barB (t : ℝ) :=
  (-2.39122)*co 1 t+0.03593*co 3 t+(-0.000932)*co 5 t+(0.0002/7)*co 7 t

theorem barB_d (t : ℝ) : HasDerivAt barB (barK t) t := by
  apply (((((co_d 1 t).const_mul (-2.39122)).add
    ((co_d 3 t).const_mul 0.03593)).add
    ((co_d 5 t).const_mul (-0.000932))).add
    ((co_d 7 t).const_mul (0.0002/7))).congr_deriv
  unfold barK;push_cast;ring

@[fun_prop] theorem barB_c : Continuous barB := cont barB_d
theorem barB_m : av barB=0 := by unfold barB;av_ring;norm_num
theorem barB_p : Function.Periodic barB tau := by intro t;unfold barB;simp only [co_p _ t]

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.B_closed
#print axioms BernoulliFlow.Contraction.B_d
#print axioms BernoulliFlow.Contraction.B_m
#print axioms BernoulliFlow.Contraction.barB_d
#print axioms BernoulliFlow.Contraction.barB_m
