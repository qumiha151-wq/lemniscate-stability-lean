import LengthGrowth.Inflections.WeakCircle

/-! # Global boundedness from diameter convergence, periodicity and a fixed origin -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


variable {r L : ℝ → ℝ} {Z : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}

theorem disk_bound (p : ∀ t, 0 ≤ t → 0 < r t)
    (u : Tendsto (fun t => dilation t/r t) atTop (𝓝 1))
    (z : ∀ t, 0 ≤ t → Continuous (Z t) ∧ Function.Periodic (Z t) 4)
    (c : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ContinuousAt (Function.uncurry Z) q)
    (o : ∀ t, 0 ≤ t → (0:ℂ) ∈ range (Z t))
    {m : ℝ} (w : Tendsto (fun t => Metric.diam (range (Z t))/r t) atTop (𝓝 m)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t, 0 ≤ t → ∀ x, ‖Z t x/(dilation t:ℂ)‖ ≤ A := by
  have i : Tendsto (fun t => Metric.diam (range (Z t))/dilation t) atTop (𝓝 m) := by
    have j := w.div u one_ne_zero
    rw [div_one] at j
    apply j.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact div_div_div_cancel_right₀ (p t ht).ne' _ _
  obtain ⟨T,H⟩ := eventually_atTop.mp (i.eventually
    (gt_mem_nhds (show m < m+1 by linarith)))
  let K := Icc 0 T ×ˢ Icc (0:ℝ) (0+4)
  have d : ContinuousOn (Function.uncurry Z) K :=
    fun q hq => (c q hq.1.1).continuousWithinAt
  obtain ⟨B,b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn d
  refine ⟨max 1 (max B (m+1)),le_max_left _ _,fun t ht x => ?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dilation_pos ht)]
  apply le_max_of_le_right
  rcases le_total t T with e|e
  · have hx : Z t x ∈ range (Z t) := mem_range_self _
    rw [← (z t ht).2.image_Icc (by norm_num) 0] at hx
    obtain ⟨y,hy,i⟩ := hx
    rw [← i]
    apply le_max_of_le_left
    exact (div_le_self (norm_nonneg _)
      (Real.one_le_rpow (by linarith : 1 ≤ 1+2*t) (by norm_num : (0:ℝ) ≤ 1/4))).trans
        (b (t,y) ⟨⟨ht,e⟩,hy⟩)
  have h := (z t ht).2.compact_of_continuous (by norm_num) (z t ht).1
  have j := Metric.dist_le_diam_of_mem h.isBounded (mem_range_self x) (o t ht)
  rw [dist_zero_right] at j
  exact le_max_of_le_right ((div_le_div_of_nonneg_right j (dilation_pos ht).le).trans (H t e).le)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.disk_bound
