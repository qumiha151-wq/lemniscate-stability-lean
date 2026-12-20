import SolitonClassification.Counting.ClosedTurns

/-! # Extract the residual clock inside a strip and bound its limiting value -/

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

theorem strip_time (p : Profile) {N M k : ℕ} {y : ℝ} (v : y∈strip N M k) :
    |windowTime p (-y)|≤windowTime p (stride N M)/2+|windowTime p (slip N M k)| := by
  have u := time_strict p
  obtain ⟨a,b⟩ := abs_le.mp (strip_inside _ _ _ v)
  have h := u.monotone a
  have j := u.monotone b
  have m (x : ℝ) : windowTime p (-x)= -windowTime p x := by unfold windowTime;ring
  have w (x : ℝ) : windowTime p (x/2)=windowTime p x/2 := by unfold windowTime;ring
  rw [m,w,time_sub] at h
  rw [w,time_sub] at j
  rw [m,abs_neg]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (windowTime p (slip N M k))],
    by linarith [le_abs_self (windowTime p (slip N M k))]⟩

theorem compact_bound {x b : ℕ → ℝ} {B : ℝ}
    (v : ∀ᶠ n in atTop, |x n|≤b n) (u : Tendsto b atTop (𝓝 B)) :
    ∃ R, |R|≤B ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 R) := by
  have h : ∀ᶠ n in atTop, x n∈Icc (-(B+1)) (B+1) :=
    (v.and (u.eventually_le_const (show B<B+1 by linarith))).mono fun _ k =>
      abs_le.mp (k.1.trans k.2)
  obtain ⟨R,_,φ,f,l⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨R,le_of_tendsto_of_tendsto l.abs (u.comp f.tendsto_atTop)
    (f.tendsto_atTop.eventually v),φ,f,l⟩

theorem Turns.strip_compact {s : Series} {σ t : ℝ} {N k : ℕ} {M : ℕ → ℕ} {y : ℕ → ℝ}
    (c : Turns s σ t N M) (u : k<N) (v : ∀ᶠ n in atTop, y n∈strip N (M n) k) :
    ∃ R, |R|≤lapTime t/2 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((clockAt s (fun n => -y n)) ∘ φ) atTop (𝓝 R) := by
  have g := (c.stride_limit.div_const 2).add (c.slip_limit u).abs
  rw [abs_zero,add_zero] at g
  exact compact_bound (v.mono fun n j => strip_time (s.p n) j) g

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.strip_compact
