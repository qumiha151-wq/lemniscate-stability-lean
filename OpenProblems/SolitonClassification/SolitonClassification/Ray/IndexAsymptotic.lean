import SolitonClassification.Ray.PeriodCounts

/-! # The chosen integer and all admissible full-period counts on the squared diameter scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem index_mass : Tendsto (fun n => (f.p n).n*cycle/(f.p n).z.R^6)
    atTop (𝓝 (mass center)) := by
  apply tendsto_of_tendsto_of_dist ((mass_cont.tendsto center).comp f.terminal)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨H,g⟩ := Run.phase_limit L q c right_pos right_end e
  filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
  have q := g _ h _ (f.p n).time_window
  rw [Run.phaseScale,(f.p n).cycle_eq,add_sub_cancel_left] at q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact q

theorem counts_mass (Z : ℕ → Set ℝ)
    (i : ∀ n, crossings (f.p n).profile.c.k ⊆ Z n)
    (j : ∀ n, Z n ⊆ {s|(f.p n).profile.c.k s=0}) :
    Tendsto (fun n => (((f.p n).periodSet (Z n)).ncard:ℝ)/(f.p n).z.R^6)
      atTop (𝓝 (4*mass center/cycle)) := by
  obtain ⟨K,_,e⟩ := f.count_error
  have a : Tendsto (fun n => 4*(f.p n).n/(f.p n).z.R^6) atTop
      (𝓝 (4*mass center/cycle)) := by
    refine ((f.index_mass.const_mul 4).div_const cycle).congr fun n => ?_
    have := cycle_pos
    have := (f.p n).z.pos
    field_simp
  have b := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp f.scale).const_div_atTop K
  apply tendsto_of_tendsto_of_dist a
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b
  filter_upwards [e] with n g
  have u := (f.p n).z.pos
  rw [dist_comm,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (f.p n).z.R^6)]
  exact (div_le_div_of_nonneg_right (g _ (i _) (j _)).2 (by positivity : 0 ≤ (f.p n).z.R^6)).trans_eq
    (by simp only [Function.comp_apply];field_simp)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.index_mass
#print axioms ClosedSimilarity.Limits.Ray.Series.counts_mass
