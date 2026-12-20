import SolitonClassification.Counting.PhaseDivision

/-! # Lift convergence from integer wave samples to all real sample times -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

def shift (s : Series) (d x : ℕ → ℝ) (n : ℕ) := arcTime (s.p n) (d n) (x n)

variable {s : Series} {a d x : ℕ → ℝ} {m : ℕ → ℕ} {z : Frame}
    {θ σ t T : ℝ}

theorem seen_bounded (f : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (i : 0<z.1.2) {I : Set ℝ} (u : IsCompact I) (p : ∀ᶠ n in atTop, x n∈I) :
    Tendsto (s.atFrame a (shift s d x)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε j
  have k := LocalArc.compact_event (P:=fun n r => dist (s.seen a d n r) z<ε)
    u (fun r _ => (seen_limit f h i r).eventually (Metric.ball_mem_nhds z j))
  exact (k.and p).mono fun n e => e.1 _ e.2

theorem at_waves (b : s.LaunchAt σ t θ a d) (p : s.Many m T) :
    Tendsto (s.atFrame a (s.nextWave d m)) atTop (𝓝 (modelEnd σ t T 0)) := by
  obtain ⟨_,_,_,v⟩ := passage_exists b.sign b.ratio p
    (show Tendsto (0:ℕ → ℝ) atTop (𝓝 0) from tendsto_const_nhds) θ
  simpa only [add_zero] using! v.target b.start b.crest

theorem shift_split (s : Series) (d x : ℕ → ℝ) (m : ℕ → ℕ) :
    shift s (s.nextWave d m) (fun n => x n-waves (m n))=shift s d x := by
  funext n
  rw [shift,shift,arcTime,arcTime,nextWave,time_sub,time_waves]
  ring

theorem at_phase (b : s.LaunchAt σ t θ a d) (i : 0<T)
    (l : Tendsto (clockAt s x) atTop (𝓝 T)) :
    Tendsto (s.atFrame a (shift s d x)) atTop (𝓝 (modelEnd σ t T 0)) := by
  obtain ⟨q,p⟩ := phase_division i l
  rw [←shift_split _ _ _ (whole ∘ x)]
  exact seen_bounded (s.next_launch b.start _) (at_waves b q)
    (end_data b.ratio _ _ _).1 isCompact_Icc p

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.seen_bounded
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.at_phase
