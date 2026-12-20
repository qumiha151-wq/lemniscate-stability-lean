import SolitonClassification.Limits.SelectionGap

/-! # Quantitative localization of both possible ratios and a uniform exclusion below the minimum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem measured_pair {x y δ ε B : ℝ} {p : Profile} {u : ℝ}
    (i : x∈Ioo (0:ℝ) 1) (j : y∈Ioo (0:ℝ) 1) (f : paired x y)
    (d : 0<δ) (b : Returns δ B p u) (h : Estimate p u ε) :
    gapFactor x y*min |p.minimumStress-x^2| |p.minimumStress-y^2|^2 <
      |measuredAngle p u-angle x|+ε := by
  obtain ⟨t,r⟩ := ratio_range b d
  have k := nearest_distance i j t f
  rw [r] at k
  have m := h.inflection
  rw [countError,abs_sub_comm] at m
  have v := abs_sub_abs_le_abs_sub (angle (stressRatio p)-angle x) (measuredAngle p u-angle x)
  rw [sub_sub_sub_cancel_right] at v
  linarith only [k,v,m]

theorem uniform_lower {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ¬p.TwoRoots → ∀ u, Returns δ B p u →
      bottom+gapFactor optimum optimum*(p.minimumStress-optimum^2)^2-ε<measuredAngle p u ∧
      targetFactor*|p.minimumStress-target^2| < |measuredAngle p u|+ε := by
  obtain ⟨R,h⟩ := bounded_rotation d i B
  exact ⟨R,fun p r f u m => ⟨measured_lower d m (h p r f u m),measured_target d m (h p r f u m)⟩⟩

theorem window_bound {c : ℝ} (b : c∈Ioo bottom edge) :
    ∃ x y, x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (0:ℝ) 1 ∧ x≠y ∧ angle x=c ∧ angle y=c ∧
      0<gapFactor x y ∧ ∀ δ ε : ℝ, 0<δ → 0<ε → ∀ B, ∃ R, ∀ p : Profile,
        R≤p.H → ¬p.TwoRoots → ∀ u, Returns δ B p u →
          gapFactor x y*min |p.minimumStress-x^2| |p.minimumStress-y^2|^2 <
            |measuredAngle p u-c|+ε := by
  obtain ⟨x,y,i,j,k,m,n,_⟩ := two_levels b
  refine ⟨x,y,i,j,k,m,n,gapFactor_pos i j,fun _ _ d v B => ?_⟩
  obtain ⟨R,h⟩ := bounded_rotation d v B
  refine ⟨R,fun p r f u a => ?_⟩
  rw [←m]
  exact measured_pair i j (same_level i j (m.trans n.symm) k) d a (h p r f u a)

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.measured_pair
#print axioms ClosedSimilarity.Limits.Selected.uniform_lower
#print axioms ClosedSimilarity.Limits.Selected.window_bound
