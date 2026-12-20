import SolitonClassification.Limits.InverseWindow

/-! # The two limiting ratios and selection from an error smaller than inverse squared stress -/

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

theorem window_iff {c : ℝ} (v : c∈Ioo bottom edge) :
    ∃ x y, x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (0:ℝ) 1 ∧ x≠y ∧
      angle x=c ∧ angle y=c ∧ 0<deriv angle x ∧ deriv angle y<0 ∧
      (Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 c) ↔
       Tendsto (fun n => min |(p n).minimumStress-x^2| |(p n).minimumStress-y^2|)
         atTop (𝓝 0)) := by
  obtain ⟨x,y,i,j,k,m,n,t,w⟩ := two_levels v
  refine ⟨x,y,i,j,k,m,n,t,w,?_⟩
  rw [←m]
  exact pair_iff d h b i j (same_level i j (m.trans n.symm) k)

theorem small_angle_iff :
    Tendsto (fun n => scaledError (p n) (u n) (turns (p n) (u n))) atTop (𝓝 0) ↔
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (target^2)) := by
  have v := (asymptotic d h b).2.2.2.1
  constructor
  · intro i
    have j := i.sub v
    simp only [stressError,sub_zero,sub_sub_cancel] at j
    apply (selected_iff d h b).mp
    apply (read_limit d h b).mpr
    have t := j.abs.const_mul (massRatio 1^2)
    rw [abs_zero,mul_zero] at t
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
    filter_upwards [b] with n z
    have r := (ratio_range z.2 d).1
    rw [Real.norm_eq_abs,←mass_scale r.1,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have w := omega0_pos
    have y := period_pos
    have o := r.1
    have q := r.2
    unfold massRatio quarterMass
    gcongr
  intro g
  have t := (coefficient_cont target_bounds.1).tendsto.comp (measured_ratio target_bounds.1 g)
  have j := v.add t
  have k : coefficient target=0 := by rw [coefficient,target_eq,zero_div]
  simpa only [Function.comp_def,stressError,sub_add_cancel,k,add_zero] using j

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.window_iff
#print axioms ClosedSimilarity.Limits.Selected.small_angle_iff
