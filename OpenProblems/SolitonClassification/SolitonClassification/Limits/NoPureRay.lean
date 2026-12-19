import SolitonClassification.Limits.LiveRegion

/-! # Every nontrivial component contains a traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem region_center (h : 0<reach Y W s) :
    ∃ c∈region Y W s, c∈centers Y W := by
  by_contra! blank
  have m := member_region h
  have z (t) (i : t∈region Y W s) : W t=0 := by
    by_contra j
    obtain ⟨c,⟨u,v⟩,_⟩ := a.through (norm_pos_iff.mpr j)
    exact blank c (span_in_region i (norm_pos_iff.mpr j) u) v
  have nz (t) (i : t∈region Y W s) : 0<‖Y t‖ := by
    simpa only [reach_zero (z t i)] using live i
  obtain ⟨b,v,unit,e,g⟩ := a.radial_segment (region_convex Y W s) (a.region_open s) m z nz
  have r (t) (i : t∈closure (region Y W s)) : ‖Y t‖=|t-b| := by
    rw [(g t i).1,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have sub : closure (region Y W s) ⊆ Icc (b-Profile.radiusBound) (b+Profile.radiusBound) := by
    intro t i
    have w := a.bound t
    rw [r t i,abs_le] at w
    exact ⟨by linarith [w.1],by linarith [w.2]⟩
  have k := isCompact_Icc.of_isClosed_subset isClosed_closure sub
  let f (t : ℝ) := (t-b)^2
  obtain ⟨t,i,d⟩ := k.exists_isMaxOn (nonempty_of_mem (subset_closure m))
    (show Continuous f by unfold f;fun_prop).continuousOn
  have u : 0<f t := lt_of_lt_of_le (sq_pos_of_ne_zero
    (sub_ne_zero.mpr (show s≠b by rintro rfl;exact e m))) (d (subset_closure m))
  have p : Y t≠0 := by
    rw [←norm_pos_iff,r t i,abs_pos]
    intro l
    simp [f,l] at u
  have j := extend_region h i (reach_pos.mpr (.inl p))
  have top : IsLocalMax f t :=
    ((a.region_open s).eventually_mem j).mono fun _ i => d (subset_closure i)
  have y := top.hasDerivAt_eq_zero (((hasDerivAt_id' t).sub_const b).pow 2)
  norm_num at y
  exact e ((show t=b by linarith) ▸ j)

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.region_center
