import SolitonClassification.Cycles.LocalIncrement

/-! # Determine both derivative constraints on a half-shifted orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure HalfStep (G J : E → E) (x : E) : Prop where
  closes : G (G x)=J x
  next : G (J x)=J (G x)
  twice : G (J (J x))=J (J (G x))

variable {J G : ℕ → E → E} {z v : E} {c : ℕ → ℝ} {L A : E →L[ℝ] E}
    {x : ℕ → E} {B : E → E} (p : Pulse J z c v L) (a : Tendsto x atTop (𝓝 z))
    (q : Quadratic G z A B) (s : Unipotent A)
    (g : Tendsto (fun n => G n (x n)) atTop (𝓝 z))
    (e : ∀ᶠ n in atTop, HalfStep (G n) (J n) (x n))

include p a q g e

theorem linear_constraint : A v=v := by
  apply tangent_fixed q.first a (p.stays a) (p.step a)
  apply (p.step g).congr'
  filter_upwards [e] with n h
  rw [h.next]

theorem hessian_constraint : A (L v)+B v=L v := by
  apply q.same_acceleration a (p.stays a) (p.stays (p.stays a)) (p.step a) (p.acceleration a)
  apply (p.acceleration g).congr'
  filter_upwards [e] with n h
  dsimp only [twice]
  rw [h.next,h.twice]

include s in
theorem half_lead [ProperSpace E] :
    Tendsto (fun n => c n • (G n (x n)-x n)) atTop (𝓝 ((1/2:ℝ) • v)) := by
  have h : Carries (1+A) (fun n => G n (x n)-x n) (fun n => J n (x n)-x n) := by
    apply ((Carries.refl _).add (q.first g a)).congr
    filter_upwards [e] with n b
    rw [b.closes]
    abel
  have k : Function.Injective (1+A : E →L[ℝ] E) := by
    simpa [total] using total_injective s (by decide : 0<2)
  apply h.pull k
  have y : (1+A : E →L[ℝ] E) ((1/2:ℝ) • v)=v := by
    simp only [add_apply,one_apply_eq_self,map_smul,linear_constraint p a q g e]
    module
  rw [y]
  exact p.step a

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.hessian_constraint
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.half_lead
