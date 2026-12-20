import SolitonClassification.Counting.RowCondition

/-! # A moving first wave can be sampled between one and two full profile periods -/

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

theorem dur_mono (p : Profile) : StrictMono (Cycles.duration p) := by
  intro i j h
  rw [←time_waves,←time_waves]
  exact time_strict p (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) cycle_pos)

theorem duration_twice (p : Profile) (m : ℕ) :
    Cycles.duration p (2*m)=2*Cycles.duration p m := by
  rw [two_mul,duration_add,two_mul]

variable {N k : ℕ}
namespace Survey
variable (b : Survey N)

theorem wave_subsequence {m : ℕ → ℕ} (h : ∀ n, m n∈Ico (b.M n) (2*b.M n)) :
    ∃ T, lapTime b.t≤T ∧ ∃ φ : ℕ → ℕ, ∃ f : StrictMono φ,
      (b.sub f).s.Many (m ∘ φ) T := by
  have p := b.turns.count.2
  have m₁ : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (h n).1) b.turns.count.1
  have l (n) := (dur_mono (b.s.p n)).monotone (h n).1
  have v (n) := dur_mono (b.s.p n) (h n).2
  simp only [duration_twice] at v
  have t := turn_positive b.t
  have z : 1≤(N:ℝ) := by exact_mod_cast b.turns.positive
  have y : lapTime b.t≤(N:ℝ)*lapTime b.t := le_mul_of_one_le_left t.le z
  have w : ∀ᶠ n in atTop, elapsedWaves b.s m n∈Icc 0 (2*(N*lapTime b.t+1)) := by
    filter_upwards [p.eventually_le_const (by linarith : N*lapTime b.t<N*lapTime b.t+1),
      p.eventually (lt_mem_nhds (t.trans_le y))] with n a c
    exact ⟨c.le.trans (l n),by unfold elapsedWaves;linarith [v n]⟩
  obtain ⟨T,_,φ,f,r⟩ := isCompact_Icc.tendsto_subseq' w.frequently
  exact ⟨T,y.trans (le_of_tendsto_of_tendsto (p.comp f.tendsto_atTop) r
    (Eventually.of_forall fun n => l (φ n))),φ,f,m₁.comp f.tendsto_atTop,r⟩

theorem fixed_residue (i : k<N) :
    ∃ r : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, residue N (b.M (φ n)) k=r := by
  have h : ∃ᶠ n in atTop, ∃ r∈Finset.range N, residue N (b.M n) k=r :=
    (Eventually.of_forall fun n => ⟨_,Finset.mem_range.mpr
      (residue_lt i (b.turns.prime n)),rfl⟩).frequently
  obtain ⟨r,_,e⟩ := (Finset.frequently_exists _).mp h
  exact ⟨r,extraction_of_frequently_atTop e⟩

end Survey

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Survey.wave_subsequence
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Survey.fixed_residue
