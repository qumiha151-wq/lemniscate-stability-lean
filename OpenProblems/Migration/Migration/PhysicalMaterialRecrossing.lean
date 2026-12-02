import Migration.MaterialRecrossing

noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
open MigrationGeometry.MaterialRecrossing
variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

/-- Material backtracking on a connected constant-height component, under the normal
physical flow. The position is assumed continuous on the closed time interval,
so the starting slice may be the one-sided initial trace. -/
theorem open_material_arc_recrosses
    (hf : c.IsNormalFEF) (H : ℂ→L[ℝ] ℝ) {a b z : ℝ}
    (slab : Ioo a b ⊆ I)
    (poscont : ContinuousOn (fun p : ℝ×ℝ=>c.position p.1 p.2) (Icc a b ×ˢ univ))
    (start : ∀u,z<H (c.position a u)) (finish : ∀u,H (c.position b u)<z)
    {K : Set (ℝ×ℝ)} (conn : IsPreconnected K)
    (interior : ∀p∈K,p.1 ∈ Ioo a b)
    (level : ∀p∈K,H (c.position p.1 p.2)=z)
    (neg : ∃p∈K,force (c.position p.1) p.2<0)
    (pos : ∃p∈K,0<force (c.position p.1) p.2)
    (avoid : ∀p∈K,force (c.position p.1) p.2=0 → H (normal (c.position p.1) p.2)≠0) :
    ∃p∈K,0< -force (c.position p.1) p.2*H (normal (c.position p.1) p.2) ∧
      ∃l∈Ioo a p.1,∃h∈Ioo p.1 b,∀ᶠ u in 𝓝 p.2,
        H (c.position l u)<z ∧ z<H (c.position h u) ∧
        ∃r₁∈Ioo a l,∃r₂∈Ioo l h,∃r₃∈Ioo h b,
          H (c.position r₁ u)=z ∧ H (c.position r₂ u)=z ∧ H (c.position r₃ u)=z := by
  have ks : K ⊆ I ×ˢ (univ : Set ℝ) := fun p hp=>⟨slab (interior p hp),mem_univ _⟩
  have fcont := c.force_joint_smooth.continuousOn.mono ks
  have ncont := (H.continuous.comp_continuousOn c.normal_joint_smooth.continuousOn).mono ks
  obtain ⟨p,hp,back⟩ := negative_product_on_component conn fcont ncont neg pos avoid
  have inc : 0< -force (c.position p.1) p.2*H (normal (c.position p.1) p.2) := by
    rw [neg_mul]; exact neg_pos.mpr back
  have der := H.hasFDerivAt.comp_hasDerivAt p.1 (hf p.1 (slab (interior p hp)) p.2)
  have d : HasDerivAt (fun t=>H (c.position t p.2))
      (-force (c.position p.1) p.2*H (normal (c.position p.1) p.2)) p.1 := by
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using der
  obtain ⟨l,hl,h,hh,lo,hi⟩ := straddle_of_positive_derivative (interior p hp).1
    (interior p hp).2 d inc
  change H (c.position l p.2)<H (c.position p.1 p.2) at lo
  change H (c.position p.1 p.2)<H (c.position h p.2) at hi
  rw [level p hp] at lo hi
  have L := H.continuous.comp (c.position_slice_smooth
    (slab (show l∈Ioo a b from ⟨hl.1,hl.2.trans (interior p hp).2⟩))).continuous
  have U := H.continuous.comp (c.position_slice_smooth
    (slab (show h∈Ioo a b from ⟨(interior p hp).1.trans hh.1,hh.2⟩))).continuous
  have low : ∀ᶠ u in 𝓝 p.2,H (c.position l u)<z := L.continuousAt.eventually (gt_mem_nhds lo)
  have high : ∀ᶠ u in 𝓝 p.2,z<H (c.position h u) := U.continuousAt.eventually (lt_mem_nhds hi)
  refine ⟨p,hp,inc,l,hl,h,hh,?_⟩
  filter_upwards [low,high] with u lu hu
  have tc : ContinuousOn (fun t=>H (c.position t u)) (Icc a b) :=
    H.continuous.comp_continuousOn (poscont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht=>⟨ht,mem_univ _⟩))
  exact ⟨lu,hu,three_level_visits hl.1 (hl.2.trans hh.1) hh.2 tc (start u) lu hu (finish u)⟩

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.open_material_arc_recrosses

