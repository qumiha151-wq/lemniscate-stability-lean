import SolitonClassification.Gap.EnergyOscillation

/-! # Move the projection to the initial energy on the full support interval -/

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

open Exponential
namespace Support
variable (s : Support)


def error (k t : ℝ) :=
  conj (s.E 0)*s.force t-s.correction drift k t+defect drift k

theorem error_le (k t : ℝ) : ‖s.error k t‖≤‖s.E t-s.E 0‖* ‖s.force t‖+
    ‖conj (s.E t)*s.force t-s.correction drift k t+defect drift k‖ := by
  rw [error,show conj (s.E 0)*s.force t-s.correction drift k t+defect drift k=
    -(conj (s.E t-s.E 0)*s.force t)+(conj (s.E t)*s.force t-s.correction drift k t+defect drift k)
    by rw [map_sub];ring]
  apply (norm_add_le _ _).trans
  rw [norm_neg,norm_mul,Complex.norm_conj]

end Support

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem frozen (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ t∈Icc 0 (s n).l, ‖(s n).error k t‖≤ε := by
  apply a.uniform (P := fun s t => t∈Icc 0 s.l → ‖s.error k t‖≤ε)
  intro u t b o
  let M := ‖o.current k‖+1
  have i : 0<M := by unfold M;positivity
  have j : ‖o.current k‖<M := lt_add_one _
  have p := div_pos h two_pos
  filter_upwards [b.projected _ p,b.varies _ (div_pos p i),
    (o.force_norm b).eventually_lt_const j] with n v f l g
  apply ((u n).error_le _ _).trans
  have w := mul_le_mul (f (t n) g) l.le (norm_nonneg _) (div_pos p i).le
  rw [div_mul_cancel₀ _ i.ne'] at w
  linarith only [v (t n),w]

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.frozen
