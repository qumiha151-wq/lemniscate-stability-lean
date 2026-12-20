import SolitonClassification.Limits.MeasuredWindow

/-! # Pass between observed drift and the exact scalar polynomial in either direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

variable {δ B : ℝ} {p : ℕ → Profile} {u : ℕ → ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (b : ∀ᶠ n in atTop, ¬(p n).TwoRoots ∧ Returns δ B (p n) (u n))
include d h b

theorem read_limit {c : ℝ} :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 c) ↔
    Tendsto (fun n => angle (stressRatio (p n))) atTop (𝓝 c) := by
  have j := (asymptotic d h b).2.2.2.2
  constructor
  · intro i
    have v := i.sub j
    simp only [countError,sub_zero,sub_sub_cancel] at v
    exact v
  intro i
  have v := j.add i
  simp only [countError,zero_add,sub_add_cancel] at v
  exact v

theorem angle_at_limit {x : ℝ} (i : 0<x)
    (l : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (x^2))) :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 (angle x)) :=
  (read_limit d h b).mpr ((angle_d i).continuousAt.tendsto.comp (measured_ratio i l))

theorem lower_limit {c : ℝ} (l : Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 c)) :
    bottom≤c :=
  ge_of_tendsto ((read_limit d h b).mp l) (Eventually.of_forall fun _ => lower_angle _)

theorem selected_iff :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (target^2)) := by
  refine ⟨fun l => ?_,fun i => ?_⟩
  · have v := ((read_limit d h b).mp l).abs.div_const targetFactor
    rw [abs_zero,zero_div] at v
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ v
    filter_upwards [b] with n r
    obtain ⟨i,j⟩ := ratio_range r.2 d
    have t := target_distance i
    rw [j] at t
    rw [Real.norm_eq_abs,le_div_iff₀ targetFactor_pos,mul_comm]
    exact t
  simpa only [target_simple.1] using angle_at_limit d h b target_bounds.1 i

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.read_limit
#print axioms ClosedSimilarity.Limits.Selected.angle_at_limit
#print axioms ClosedSimilarity.Limits.Selected.lower_limit
#print axioms ClosedSimilarity.Limits.Selected.selected_iff
