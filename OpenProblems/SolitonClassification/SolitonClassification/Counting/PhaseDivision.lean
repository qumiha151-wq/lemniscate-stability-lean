import SolitonClassification.Counting.PhaseUnits

/-! # Take the integer wave part of a phase with a positive slow-time limit -/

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

def whole (x : ℝ) := ⌊x/cycle⌋₊

theorem split_phase {x : ℝ} (h : 0≤x) : x-waves (whole x)∈Ico 0 cycle := by
  have a := Nat.floor_le (div_nonneg h cycle_pos.le)
  have b := Nat.lt_floor_add_one (x/cycle)
  unfold waves whole
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ cycle_pos).mp a),
    by linarith [(div_lt_iff₀ cycle_pos).mp b]⟩

variable {s : Series} {x : ℕ → ℝ} {T : ℝ}

theorem large_phase (i : 0<T) (l : Tendsto (clockAt s x) atTop (𝓝 T)) :
    Tendsto x atTop atTop := by
  have h := (s.high.atTop_mul_pos i l).atTop_div_const (show 0<√(2:ℝ) by positivity)
  apply h.congr
  intro n
  rw [←H,slow_factor,mul_div_cancel_right₀ _ (by positivity)]

theorem clock_bounded {a b : ℝ} (h : ∀ᶠ n in atTop, x n∈Icc a b) (s : Series) :
    Tendsto (clockAt s x) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (time_small s a) (time_small s b)
    (h.mono fun n q => (time_strict (s.p n)).monotone q.1)
    (h.mono fun n q => (time_strict (s.p n)).monotone q.2)

theorem phase_division (i : 0<T) (l : Tendsto (clockAt s x) atTop (𝓝 T)) :
    s.Many (whole ∘ x) T ∧ ∀ᶠ n in atTop, x n-waves (whole (x n))∈Icc 0 cycle := by
  have y := large_phase i l
  have a := (y.eventually (eventually_ge_atTop 0)).mono
    (fun n h => Ico_subset_Icc_self (split_phase h))
  refine ⟨⟨tendsto_nat_floor_atTop.comp (y.atTop_div_const cycle_pos),?_⟩,a⟩
  have m := l.sub (clock_bounded (x:=fun n => x n-waves (whole (x n))) a s)
  rw [sub_zero] at m
  apply m.congr
  intro n
  rw [clockAt,clockAt,time_sub,sub_sub_cancel,time_waves,Function.comp_apply]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.phase_division
