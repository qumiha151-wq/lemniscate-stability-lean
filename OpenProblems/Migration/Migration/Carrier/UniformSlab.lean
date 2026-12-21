import Migration.Carrier.SmoothScheme

/-! # Uniform neighborhoods of compact parameter sets and bounds of all mixed derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}


omit [NormedSpace ℝ E] in
theorem open_slab {K : Set E} {S : Set (ℝ × E)} (c : IsCompact K)
    (d : ∀ p ∈ K, S ∈ 𝓝 ((0 : ℝ),p)) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (-δ) δ ×ˢ K ⊆ S := by
  have h : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨e,p⟩ ⟨(he : e ∈ ({0} : Set ℝ)),hp⟩
    obtain rfl := mem_singleton_iff.mp he
    exact mem_interior_iff_mem_nhds.mpr (d p hp)
  obtain ⟨u,_,o,_,l,m,r⟩ := generalized_tube_lemma isCompact_singleton c isOpen_interior h
  obtain ⟨s,hs,b⟩ := Metric.mem_nhds_iff.mp
    (o.mem_nhds (l (mem_singleton (0:ℝ))))
  refine ⟨s/2,by positivity,?_⟩
  rintro ⟨e,p⟩ ⟨he,hp⟩
  refine interior_subset (r ⟨b ?_,m hp⟩)
  change e ∈ Icc _ _ at he
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (abs_le.mpr he) (by linarith)

def BoundedJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (f : E → F) :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ k f p‖ ≤ C

theorem compact_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → F} (c : IsCompact S)
    (d : ∀ p ∈ S, ContDiffAt ℝ ∞ f p) : BoundedJets S f :=
  fun k => c.exists_bound_of_continuousOn
    fun p hp => ((d p hp).continuousAt_iteratedFDeriv (k := k)
      (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))).continuousWithinAt

theorem BoundedJets.zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → F} (d : BoundedJets S f) : ∃ C : ℝ, ∀ p ∈ S, ‖f p‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using d 0

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.open_slab
#print axioms MigrationGeometry.Carrier.Modulation.compact_jets
#print axioms MigrationGeometry.Carrier.Modulation.BoundedJets.zero
