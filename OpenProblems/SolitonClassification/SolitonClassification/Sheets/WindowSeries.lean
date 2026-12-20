import SolitonClassification.Sheets.SpeedResponse

/-! # Realize the variation along a full local solution, uniformly up to the endpoints -/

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
structure ProbeSeries (θ : ℝ) (z : Frame) (J : Window)
    (c : ℕ → ℝ) (x : ℕ → ℝ → Frame) : Prop where
  high : Tendsto c atTop atTop
  equation : ∀ᶠ n in atTop,
    (probe θ span).Solves (drive (windowForce span) (c n)⁻¹) (admissibleAt span)
      ⊤ ((c n)⁻¹,0) z (x n) ∧ x n 1=halfMap J (fun _ => 0) c n z
  localLimit : ∀ s∈Icc (0:ℝ) 1, Tendsto
    (fun p => c p.1 • (x p.1 p.2-z)) (focus s) (𝓝 (modelWave θ z s))

variable {θ : ℝ} {z : Frame} {J : Window} {c : ℕ → ℝ} {x : ℕ → ℝ → Frame}

theorem ProbeSeries.small (v : ProbeSeries θ z J c x) {s : ℝ} (i : s∈Icc (0:ℝ) 1) :
    Tendsto (fun p => x p.1 p.2) (focus s) (𝓝 z) := by
  have b : Tendsto (fun p : ℕ × ℝ => c p.1) (focus s) atTop := v.high.comp tendsto_fst
  have k := (b.inv_tendsto_atTop.smul (v.localLimit s i)).add_const z
  rw [zero_smul,zero_add] at k
  apply k.congr'
  filter_upwards [b.eventually (eventually_gt_atTop 0)] with r j
  rw [Pi.inv_apply,inv_smul_smul₀ j.ne',sub_add_cancel]

theorem ProbeSeries.ends (v : ProbeSeries θ z J c x) :
    Tendsto (fun n => x n 1) atTop (𝓝 z) :=
  (v.small (right_mem_Icc.mpr zero_le_one)).comp (at_focus 1)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.ProbeSeries.small
