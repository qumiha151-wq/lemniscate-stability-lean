import LengthGrowth.ActualFlow.StripAll
import LengthGrowth.ActualFlow.StripRhs
import LengthGrowth.ActualFlow.StripTime

/-! Pointwise curvature evolution on the whole closed quarter interval.
There is no prescribed high-order regularity at the initial time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

open scoped ContDiff
namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem classical_cont (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry (stripRhs l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) :=
  h.strip_rhs_cont ha ht (h.strip_all ha ht 4).1

theorem classical_integral (ha : 0 < a) (ht : a ≤ T) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    W T 0 z - W a 0 z = ∫ r in a..T, stripRhs l W r z :=
  h.strip_integral ha ht (h.classical_cont ha ht)
    (h.strip_rhs_eq ha ht (h.strip_all ha ht 4).1) ⟨ht,le_rfl⟩ hz

theorem strip_classical {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => W r 0 z) (stripRhs l W t z) t := by
  have ha : 0 < t/2 := by positivity
  have hu : t/2 ≤ t+1 := by linarith
  exact h.strip_time ha hu (h.classical_cont ha hu)
    (h.strip_rhs_eq ha hu (h.strip_all ha hu 4).1) ⟨by linarith,by linarith⟩ hz

end UnitFlow

theorem strip_exists :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < 1/8 ∧ ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧
      ∃ (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (Q : ℝ → ℝ → ℝ),
        UnitFlow R ω₀ l W Q ∧
        (∀ a T : ℝ, 0 < a → a ≤ T →
          ContinuousOn (Function.uncurry (stripRhs l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) ∧
          ∀ n, ContinuousOn (Function.uncurry (stripJet (fun t => W t 0) n))
            (Icc a T ×ˢ Icc (0:ℝ) 1)) ∧
        (∀ t, 0 < t → ContDiffOn ℝ ∞ (W t 0) (Icc (0:ℝ) 1) ∧
          (∀ n, stripJet (fun r => W r 0) (2*n) t 0 = 0 ∧
            stripJet (fun r => W r 0) (2*n+1) t 1 = 0) ∧
          ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => W r 0 z) (stripRhs l W t z) t) := by
  obtain ⟨ω₀,hw,hu,h⟩ := unit_flow_exists
  refine ⟨ω₀,hw,hu,?_⟩
  filter_upwards [h] with R hr
  obtain ⟨hb,l,W,Q,hs⟩ := hr
  exact ⟨hb,l,W,Q,hs,fun _ _ ha ht => ⟨hs.classical_cont ha ht,hs.space_continuous ha ht⟩,
    fun _ ht => ⟨hs.space_smooth ht,hs.space_ends ht,fun _ hz => hs.strip_classical ht hz⟩⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.strip_exists
