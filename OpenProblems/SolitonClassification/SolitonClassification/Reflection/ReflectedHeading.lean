import SolitonClassification.Reflection.ReflectedBody

/-! # Global stress and lifted heading derivatives -/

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

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)

include h

theorem w_d (s : ℝ) : HasDerivAt (reflected z j).w
    (moving z j H s*(-(reflected z j).w s*(reflected z j).sample W s)) s := by
  let D (u : ℝ) := moving z j H u*(-(reflected z j).w u*(reflected z j).sample W u)
  have r : Function.Periodic D 2 := by
    intro x
    dsimp only [D];rw [h.moving_p x,h.repeating W x,(w_match z j).periodic x]
  refine Glue.propagate (w_match z j) r (Glue.reflect_derivative (w_match z j) ?_ ?_) s
  · intro x b
    dsimp only [D];rw [h.moving_eq b,h.sample_eq _ b,(w_match z j).agrees b]
    exact (h.step b).snd.fst.fst
  intro x b
  dsimp only [D]
  rw [h.moving_even _ b,w_even z j x b,h.negative _ b,rev_W,at_neg,h.sample_eq _ b,
    neg_one_mul,mul_neg,mul_neg]
  rfl

theorem ψ_d (s : ℝ) : HasDerivAt (reflected z j).ψ
    (moving z j H s*((reflected z j).sample B₂ s/2)) s := by
  let D (u : ℝ) := moving z j H u*((reflected z j).sample B₂ u/2)
  have r : Function.Periodic D 2 := by
    intro x
    dsimp only [D];rw [h.moving_p x,h.repeating B₂ x]
  refine Glue.propagate h.ψ_match r (Glue.reflect_derivative h.ψ_match ?_ ?_) s
  · intro x b
    dsimp only [D];rw [h.moving_eq b,h.sample_eq _ b]
    exact (h.step b).snd.fst.snd
  intro x b
  dsimp only [D]
  rw [h.moving_even _ b,h.negative _ b,rev_angle,h.sample_eq _ b,neg_neg,one_mul]
  rfl

theorem denominator (s : ℝ) :
    0<(reflected z j).w s+small j H*(reflected z j).sample fast s := by
  have p := h.moving_pos s
  rw [moving,div_pos_iff] at p
  exact (p.resolve_right fun w => h.pos.not_gt w.1).2

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.w_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.ψ_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.denominator
