import SolitonClassification.Counting.TurnStrips

/-! # Closed sequences with a known total clock and signed winding -/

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

structure Turns (s : Series) (σ t : ℝ) (N : ℕ) (M : ℕ → ℕ) : Prop where
  positive : 0<N
  ratio : 0<t
  sign : Sign σ
  count : s.Many M (N*lapTime t)
  prime : ∀ n, Nat.Coprime N (M n)
  runs : ∀ n, (s.p n).Runs (s.g n) (s.p n).length (M n)
  winding : ∀ᶠ n in atTop, (s.p n).rotation=σ*(N*(2*π))

variable {s : Series} {σ t : ℝ} {N k : ℕ} {M : ℕ → ℕ}

theorem Turns.stride_limit (c : Turns s σ t N M) :
    Tendsto (clockAt s (fun n => stride N (M n))) atTop (𝓝 (lapTime t)) := by
  have p : 0<(N:ℝ) := by exact_mod_cast c.positive
  have h := c.count.2.div_const (N:ℝ)
  rw [mul_div_cancel_left₀ _ p.ne'] at h
  exact h.congr fun n => by
    rw [clockAt,stride,←time_waves,windowTime,windowTime]
    ring

theorem Turns.wide (c : Turns s σ t N M) :
    Tendsto (fun n => stride N (M n)) atTop atTop :=
  large_phase (turn_positive t) c.stride_limit

theorem Turns.strip_contains (c : Turns s σ t N M) (u : k<N) (D : ℝ) :
    ∀ᶠ n in atTop, Icc (-D) D ⊆ strip N (M n) k := by
  filter_upwards [c.wide.eventually (eventually_gt_atTop (2*(cycle+D)))] with n h y j
  obtain ⟨p,q⟩ := slip_bound (c.prime n) u
  exact ⟨by linarith [j.1],by linarith [j.2,cycle_pos]⟩

theorem Turns.slip_limit (c : Turns s σ t N M) (u : k<N) :
    Tendsto (clockAt s (fun n => slip N (M n) k)) atTop (𝓝 0) :=
  clock_bounded (Eventually.of_forall fun n =>
    Ico_subset_Icc_self (slip_bound (c.prime n) u)) s

theorem Turns.round_limit (c : Turns s σ t N M) (u : k<N) :
    Tendsto (elapsedWaves s (fun n => advance N (M n) k)) atTop (𝓝 (k*lapTime t)) := by
  have h := (c.slip_limit u).add (c.stride_limit.const_mul (k:ℝ))
  rw [zero_add] at h
  apply h.congr
  intro n
  rw [clockAt,slip,time_sub,time_mul,time_waves,clockAt,sub_add_cancel,elapsedWaves]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.wide
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.round_limit
