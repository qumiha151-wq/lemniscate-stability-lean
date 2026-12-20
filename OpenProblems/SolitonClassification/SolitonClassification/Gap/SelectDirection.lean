import SolitonClassification.Gap.StableSign

/-! # Cofinal extraction for bounded-turn supports with either orientation -/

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

theorem choose_tail {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n, P (φ n) := by
  choose φ m p using frequently_atTop.mp h
  exact ⟨φ,tendsto_atTop_mono m tendsto_id,p⟩

theorem choose_aligned {s : ℕ → Support} (h : Intermediate (fun n => (s n).p))
    (v : ∃ C, ∀ n, |(s n).α|≤C) :
    ∃ (k : ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧ Aligned (s ∘ φ) k := by
  have f : ∃ᶠ n in atTop, (s n).sig=1 ∨ (s n).sig= -1 :=
    (Eventually.of_forall (fun n => (s n).sign)).frequently
  have g : ∃ e, ∃ᶠ n in atTop, (s n).sig=e := by
    rcases frequently_or_distrib.mp f with i|i
    · exact ⟨1,i⟩
    · exact ⟨-1,i⟩
  obtain ⟨e,r⟩ := g
  obtain ⟨φ,t,u⟩ := choose_tail (r.and_eventually (eventually_directed h))
  obtain ⟨C,b⟩ := v
  have a : Regime (s ∘ φ) := ⟨⟨fun _ => h.pos _,h.thin.comp t,h.scale.comp t⟩,
    fun n => (u n).2,C,fun _ => b _⟩
  exact ⟨_,φ,t,a.aligned (e := e) fun n => (u n).1⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.choose_aligned
