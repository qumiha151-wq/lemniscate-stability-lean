import SolitonClassification.Limits.LevelConvergence

/-! # Two-way recovery at the minimum and throughout the two-ratio interval -/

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

theorem pair_iff {x y : ℝ} (i : x∈Ioo (0:ℝ) 1) (j : y∈Ioo (0:ℝ) 1)
    (f : paired x y) :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 (angle x)) ↔
    Tendsto (fun n => min |(p n).minimumStress-x^2| |(p n).minimumStress-y^2|) atTop (𝓝 0) := by
  rw [read_limit d h b]
  constructor
  · intro l
    have v := (((l.sub_const (angle x)).abs.div_const (gapFactor x y))).sqrt
    rw [sub_self,abs_zero,zero_div,Real.sqrt_zero] at v
    apply squeeze_zero' (Eventually.of_forall fun _ => le_min (abs_nonneg _) (abs_nonneg _)) _ v
    filter_upwards [b] with n r
    obtain ⟨a,g⟩ := ratio_range r.2 d
    have t := nearest_distance i j a f
    rw [g,mul_comm] at t
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (gapFactor_pos i j)).mpr t)
  intro l
  apply Response.via_extraction
  intro φ o
  obtain ⟨ψ,k,m⟩ := extraction_of_frequently_atTop (o.tendsto_atTop.eventually b).frequently
  obtain ⟨χ,Y,W,L,w,a,t,e,_⟩ := Returns.compact (p:=p ∘ φ ∘ ψ) (u:=u ∘ φ ∘ ψ)
    (fun n => (m n).2) d (h.comp (o.tendsto_atTop.comp k.tendsto_atTop))
  have c := a.minimum_support_limit e t (fun n => (m _).2.lap)
  have j₁ := ((c.sub_const (x^2)).abs.min (c.sub_const (y^2)).abs)
  have j₂ := tendsto_nhds_unique j₁
    (l.comp (o.tendsto_atTop.comp (k.tendsto_atTop.comp w.tendsto_atTop)))
  have r : angle (ratio Y)=angle x := by
    rcases min_choice |ratio Y^2-x^2| |ratio Y^2-y^2| with z|z
    · rw [(sq_eq_sq₀ e.ratio_bounds.1.le i.1.le).mp
        (sub_eq_zero.mp (abs_eq_zero.mp (z.symm.trans j₂)))]
    rw [(sq_eq_sq₀ e.ratio_bounds.1.le j.1.le).mp
      (sub_eq_zero.mp (abs_eq_zero.mp (z.symm.trans j₂)))]
    exact sub_eq_zero.mp ((angle_factor f y).trans (by ring))
  refine ⟨ψ ∘ χ,k.comp w,?_⟩
  rw [←r]
  exact (angle_d e.ratio_bounds.1).continuousAt.tendsto.comp (measured_ratio e.ratio_bounds.1 c)

theorem optimal_iff :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 bottom) ↔
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (optimum^2)) := by
  rw [←optimum_spec.2,pair_iff d h b optimum_spec.1 optimum_spec.1 optimal_pair]
  simp only [min_self,tendsto_iff_norm_sub_tendsto_zero (b:=optimum^2),Real.norm_eq_abs]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.pair_iff
#print axioms ClosedSimilarity.Limits.Selected.optimal_iff
