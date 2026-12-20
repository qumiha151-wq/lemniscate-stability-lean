import SolitonClassification.Gap.UnwrappedTurn

/-! # The corrected increments match the actual support increments exactly. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

structure Repeats (p : Arc) (l α : ℝ) : Prop where
  x : Function.Periodic p.x l
  y : Function.Periodic p.y l
  w : Function.Periodic p.w l
  waves : ∀ f, Function.Periodic (read p f) l
  turn : p.ψ l-p.ψ 0=α

theorem repeats {p : Exponential.Circuit} (g : p.slow.Chart) {l : ℝ}
    (h : p.SupportLap l) : Repeats (Physical.arc g) l (Physical.turn p l) := by
  refine ⟨?_,?_,p.w_period h,fun f => Exponential.Orbit.phase_period g true f h,?_⟩
  · intro t
    simp only [Physical.arc,Exponential.Orbit.X,Exponential.Orbit.s,p.w_period h t,
      p.along_period h t]
  · intro t
    simp only [Physical.arc,Exponential.Orbit.Y,Exponential.Orbit.s,p.w_period h t,
      p.across_period h t]
  · rw [turn_value g h,show (Physical.arc g).ψ 0=0 by simp [Physical.arc,cumulative],sub_zero]

namespace Repeats
variable {p : Arc} {l α : ℝ} (h : Repeats p l α)
include h

theorem primitives (t : ℝ) : radialP p (t+l)=radialP p t ∧ bearingP p (t+l)=bearingP p t := by
  simp only [radialP,bearingP,h.x t,h.y t,h.waves _ t,and_self]

theorem corrected (a b ε : ℝ) :
    Function.Periodic (xBar p a b ε) l ∧ Function.Periodic (yBar p a b ε) l ∧
    Function.Periodic (wBar p ε) l ∧ ψBar p ε l-ψBar p ε 0=α := by
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_,?_⟩
  · simp only [xBar,alongP,h.x t,h.y t,h.w t,h.waves _ t,(h.primitives t).1,(h.primitives t).2]
  · simp only [yBar,normalP,h.x t,h.y t,h.w t,h.waves _ t,(h.primitives t).1,(h.primitives t).2]
  · rw [wBar,wBar,h.w t,(h.primitives t).1]
  · have m := h.w 0
    have k := (h.primitives 0).2
    rw [zero_add] at k m
    rw [ψBar,ψBar,m,k,add_sub_add_right_eq_sub,h.turn]

end Repeats

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.repeats
#print axioms ClosedSimilarity.Limits.Selected.Gap.Repeats.corrected
