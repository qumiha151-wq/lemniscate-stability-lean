import SolitonClassification.Gap.LimitingCircle

/-! # From all compact observations to uniform estimates on the entire real line -/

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

theorem uniform {P : Support → ℝ → Prop}
    (f : ∀ {u : ℕ → Support} {t : ℕ → ℝ}, Aligned u k → Spot u t →
      ∀ᶠ n in atTop, P (u n) (t n)) : ∀ᶠ n in atTop, ∀ x, P (s n) x := by
  by_contra h
  have g : ∃ᶠ n in atTop, ∃ x, ¬P (s n) x := by simpa [frequently_atTop] using h
  obtain ⟨φ,p,v⟩ := choose_tail g
  choose t b using v
  obtain ⟨ψ,q,⟨o⟩⟩ := spot_exists (s ∘ φ) t
  obtain ⟨n,l⟩ := (f ((a.reindex p).reindex q) o).exists
  exact b (ψ n) l

theorem uniform_limit {E : Type*} [PseudoMetricSpace E] {F : Support → ℝ → E} {z : E}
    (f : ∀ {u : ℕ → Support} {t : ℕ → ℝ}, Aligned u k → Spot u t →
      Tendsto (fun n => F (u n) (t n)) atTop (𝓝 z)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ x, dist (F (s n) x) z < ε := by
  intro ε i
  exact a.uniform (P := fun u t => dist (F u t) z < ε) fun h o => Metric.tendsto_nhds.mp (f h o) ε i

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.uniform
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.uniform_limit
