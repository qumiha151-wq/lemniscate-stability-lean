import SolitonClassification.Ray.MarkedParameters

/-! # Strict face signs for heading, oscillator phase and the horizontal coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Rect

variable {L a m q c δ H : ℝ} {n : ℕ} (r : Rect L a m q c δ H n)

theorem tests (t : r.domain) (i : Fin 4) (u : i ≠ 0) :
    (t.val i = left a H i → r.test t i < 0) ∧
    (t.val i = r.right i → 0 < r.test t i) := by
  have y := r.ready t
  have j := r.time t
  fin_cases i
  · exact (u rfl).elim
  · have v := abs_lt.mp (y.angle _ j)
    change (t.val 1 = -(a/1000) → π-(r.run t).heading (t.val 3) < 0) ∧
      (t.val 1 = a/1000 → 0 < π-(r.run t).heading (t.val 3))
    constructor
    · intro e
      have w := r.sign t (σ := -1) (by norm_num) (by rw [e]; ring)
      linarith only [w,v.1]
    · intro e
      have w := r.sign t (σ := 1) (by norm_num) (by rw [one_mul,e])
      linarith only [w,v.2]
  · have v := y.clock _ j
    have p := pow_pos (r.run t).pos 6
    have m := (lt_div_iff₀ p).mp v.1
    have w := (div_lt_iff₀ p).mp v.2
    change (t.val 2 = H → (r.run t).phase (t.val 3)-crest-n*cycle < 0) ∧
      (t.val 2 = r.top → 0 < (r.run t).phase (t.val 3)-crest-n*cycle)
    constructor
    · intro e
      rw [show (r.run t).R = H from e] at w
      linarith only [w,r.low]
    · intro e
      rw [show (r.run t).R = r.top from e] at m
      linarith only [m,r.high]
  · change (t.val 3 = leftTime → -((r.run t).motion.Y (t.val 3)).re < 0) ∧
      (t.val 3 = rightTime → 0 < -((r.run t).motion.Y (t.val 3)).re)
    exact ⟨fun e => by rw [e];exact neg_neg_of_pos y.left,
      fun e => by rw [e];exact neg_pos.mpr y.right⟩

end Rect

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Rect.tests
