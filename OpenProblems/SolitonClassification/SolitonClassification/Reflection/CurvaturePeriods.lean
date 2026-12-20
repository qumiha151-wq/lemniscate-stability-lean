import SolitonClassification.Reflection.OrderedStress

/-! # No smaller support or curvature period, without a lower bound for short periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

def Primitive := ∀ a : ℝ, 0<a → Function.Periodic p.k a →
  ∃ n : ℕ, 1≤n ∧ a=n*p.length

theorem k_period_v {a : ℝ} (h : Function.Periodic p.k a) : Function.Periodic p.v a := by
  intro x
  have d := (p.k_d (x+a)).comp x ((hasDerivAt_id' x).add_const a)
  rw [show (p.k ∘ fun y => y+a)=p.k from funext h,mul_one] at d
  exact d.unique (p.k_d _)

theorem raw_stress (s : ℝ) :
    √((p.k s^2/2)^2+p.v s^2)=p.R^2*p.arc.w (p.parameter s) := by
  rw [←p.amp_sq]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),k,v,Function.comp_apply,Function.comp_apply,curvature,slope,
    mul_pow,p.U_identity]
  linear_combination p.amp (p.parameter s)^4*p.v_identity (p.parameter s)

theorem k_period_w {a : ℝ} (h : Function.Periodic p.k a) :
    Function.Periodic (p.arc.w ∘ p.parameter) a := by
  intro s
  apply mul_left_cancel₀ (sq_pos_of_pos p.Rp).ne'
  rw [Function.comp_apply,Function.comp_apply,←p.raw_stress,←p.raw_stress,
    h s,p.k_period_v h s]

theorem first_period (v : OrderedValues (p.arc.w ∘ p.parameter) p.length) : p.Primitive :=
  fun _ k y => v.multiple p.length_pos (p.k_period_w p.k_step) k (p.k_period_w y)

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.first_period
