import SolitonClassification.Mirror.AxisReadings

/-! # Take marks modulo a full geometric cycle before passing to the limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem compact_mark {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    {σ : ℝ} (h : Ellipse.Signed Y W σ) (j : ratio Y=target)
    {L : ℝ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    {x : ℕ → ℝ} (b : ∀ n, Origin (p n) (x n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t, Axis t ∧
      Tendsto (fun n => measures (p (φ n)) (x (φ n))) atTop (𝓝 (0,σ*t,level t)) := by
  choose u i v using fun n => (reading_period (p n)).exists_mem_Ico₀ (p n).length_pos (x n)
  have w : ∀ᶠ n in atTop, u n∈Icc 0 (L+1) := by
    filter_upwards [l.eventually_lt_const (show L<L+1 by linarith)] with n k
    exact ⟨(i n).1,((i n).2.trans k).le⟩
  obtain ⟨s,_,φ,k,y⟩ := isCompact_Icc.tendsto_subseq' w.frequently
  exact ⟨φ,k,measure_limit (a.extract k) e h j y (x:=x ∘ φ) (fun _ => v _) (fun _ => b _)⟩

theorem corrected_time {a : ℝ} (i : Axis a) (n : ℕ) :
    elapsedAt n target/level a=elapsedAt n a := by
  rcases axes.mp i with rfl|rfl
  · rw [level_high,div_one]
  rw [level_low,elapsedAt,elapsedAt,quarterMass,quarterMass]
  have := target_bounds.1
  have := omega0_pos
  field_simp
  ring

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.compact_mark
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.corrected_time
