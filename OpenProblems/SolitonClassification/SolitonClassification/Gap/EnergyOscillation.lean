import SolitonClassification.Gap.AngularComparison

/-! # Uniform oscillation of the corrected complex energy over one full lap -/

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

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem slow (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ x, (s n).scale* ‖(s n).force x‖ < ε := by
  apply a.uniform (P := fun s t => s.scale* ‖s.force t‖ < ε)
  intro u t b o
  have i := b.scale.mul (o.force_norm b)
  rw [zero_mul] at i
  exact i.eventually_lt_const h

theorem varies (ε : ℝ) (h : 0<ε) :
    ∀ᶠ n in atTop, ∀ x∈Icc 0 (s n).l, ‖(s n).E x-(s n).E 0‖≤ε := by
  obtain ⟨C,v⟩ := a.bounded
  have i := (a.directed 0).nonzero
  have j := (abs_pos.mpr i).trans_le (v 0)
  let B := ε/(3*C)
  have p : 0<B := div_pos h (by positivity)
  filter_upwards [a.slow B p] with n f x g
  apply ((a.directed n).varies_E p.le (fun t => (f t).le) g).trans
  calc
    _ ≤ 3*B*C := mul_le_mul_of_nonneg_left (v n) (by positivity)
    _ = ε := by unfold B;field_simp

theorem initial : Tendsto (fun n => ‖(s n).E 0‖) atTop (𝓝 (k^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  have f := a.uniform_limit (F := fun s t => ‖s.E t‖) (z := k^2)
    (fun b o => o.modulus b) ε h
  exact f.mono fun _ i => i 0

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.varies
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.initial
