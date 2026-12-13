import LengthGrowth.ActualFlow.TimeLadder
import LengthGrowth.ActualFlow.TimeJet

/-! One step of the time bootstrap. The evolution equation differentiates
all spatial jets, and the endpoint value of the drift differentiates
the length. No positive-order compatibility is imposed at time zero. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join.UnitFlow
set_option maxHeartbeats 400000

variable {n : ℕ} {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem mixed_field (hw : ∀ i, TimeReg n (stripJet (fun r => W r 0) i)) (k : ℕ) :
    Ladder n k (fun t => W t 0) := by
  refine Ladder.of_jets hw ?_ k
  intro i t ht z hz
  exact h.space_deriv ht le_rfl i t ⟨le_rfl,le_rfl⟩ z hz

theorem mixed_slope (hw : ∀ i, TimeReg n (stripJet (fun r => W r 0) i)) (k : ℕ) :
    Ladder n k (fun t => W t 1) := by
  obtain ⟨g,hd,hg⟩ := (h.mixed_field hw (k+1)).step
  apply hg.congr
  intro t ht z hz
  have hu := uniqueDiffOn_Icc_zero_one z hz
  exact ((hd t ht z hz).derivWithin hu).symm.trans
    ((h.mode_slope ht.le z).hasDerivWithinAt.derivWithin hu)

theorem mixed_zero :
    TimeReg 0 (fun t _ => l t) ∧
      ∀ i, TimeReg 0 (stripJet (fun r => W r 0) i) := by
  refine ⟨TimeReg.of_base ?_,fun i => TimeReg.of_base ?_⟩
  · exact fun _ _ _ _ => (h.length.comp continuous_fst).continuousOn
  · exact fun _ _ ha ht => h.space_continuous ha ht i

theorem mixed_step (hd : TimeReg n (fun t _ => fixedDrift (l t) (W t) 1))
    (hr : ∀ k, Ladder n k (stripRhs l W)) :
    TimeReg (n+1) (fun t _ => l t) ∧
      ∀ i, TimeReg (n+1) (stripJet (fun r => W r 0) i) := by
  refine ⟨TimeReg.of_step (g := fun t _ => -fixedDrift (l t) (W t) 1)
    h.mixed_zero.1.base ?_ hd.neg,?_⟩
  · exact fun t ht _ _ => h.law t ht
  · intro i
    refine TimeReg.of_step (g := stripJet (stripRhs l W) i)
      (h.mixed_zero.2 i).base ?_ (hr i).jet
    exact fun _ ht _ hz => h.jet_time ht i hz

#print axioms mixed_field
#print axioms mixed_slope
#print axioms mixed_zero
#print axioms mixed_step

end LengthGrowth.RotatingFront.Rows.Join.UnitFlow
