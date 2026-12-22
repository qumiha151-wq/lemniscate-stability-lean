import Migration.Carrier.Macro.FreeEnds

/-! # A uniform time derivative bound on the fixed period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b M T L d t : ℝ} {c : ℝ × ℝ → ℝ}

theorem spatial_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (p : Continuous f) (h : ∀ t r, f (t,r+2*π) = f (t,r)) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x, ‖f (t,x)‖ ≤ K := by
  obtain ⟨K,w⟩ := ((isCompact_Icc (a:=a) (b:=b)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=0+2*π))).exists_bound_of_continuousOn p.continuousOn
  refine ⟨max 0 K,le_max_left ..,fun t ht x => ?_⟩
  have l : Function.Periodic (fun r => f (t,r)) (2*π) := h t
  obtain ⟨y,j,e⟩ := l.exists_mem_Ico (by positivity) x 0
  exact (congrArg norm e).trans_le ((w _ ⟨ht,Ico_subset_Icc_self j⟩).trans (le_max_right ..))

def timeRate (c : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ c z (1,0)

theorem timeRate_d (h : Rate c a b d) (t x : ℝ) :
    HasDerivAt (fun s => c (s,x)) (timeRate c (t,x)) t :=
  ((h.smooth.differentiable (by decide)) (t,x)).hasFDerivAt.comp_hasDerivAt t
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) t x).hasDerivAt

theorem timeRate_cont (h : Rate c a b d) : Continuous (timeRate c) :=
  (h.smooth.continuous_fderiv (by decide)).clm_apply continuous_const

theorem timeRate_bound (h : Rate c a b d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x, ‖timeRate c (t,x)‖ ≤ K := by
  apply spatial_bound (timeRate_cont h)
  intro t r
  exact (timeRate_d h t (r+2*π)).unique
    ((timeRate_d h t r).congr_of_eventuallyEq (Eventually.of_forall fun z => h.period z r))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.timeRate_bound
