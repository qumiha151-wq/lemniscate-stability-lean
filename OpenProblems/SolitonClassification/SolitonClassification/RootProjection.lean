import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Complex Set Filter Metric Topology
open scoped Topology
namespace ClosedSimilarity.AlgebraicRoot

abbrev RootSpace {X : Type*} (F : X × ℂ → ℂ) := {v : X × ℂ // F v=0}

def projection {X : Type*} (F : X × ℂ → ℂ) (v : RootSpace F) : X := v.1.1

/-- A continuous equation with locally bounded roots has proper projection on the parameter. -/
theorem projection_proper {X : Type*} [MetricSpace X] {F : X × ℂ → ℂ}
    (cont : Continuous F)
    (bounds : ∀x : X, ∃M : ℝ, 0≤M ∧ ∀ᶠ y in 𝓝 x, ∀w, F (y,w)=0 → ‖w‖≤M) :
    IsProperMap (projection F) := by
  classical
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_fst.comp continuous_subtype_val,?_⟩
  intro K hK
  choose M pos cap using bounds
  let U := fun x : X => {y : X | ∀w, F (y,w)=0 → ‖w‖≤M x}
  obtain ⟨s,_,cover⟩ := hK.elim_nhds_subcover U (fun x _=>cap x)
  let C := ∑x ∈ s,M x
  have bound {x : X} (hx : x∈K) {w : ℂ} (root : F (x,w)=0) : ‖w‖≤C := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨ys,yx⟩ := mem_iUnion.mp hy
    exact (yx w root).trans (Finset.single_le_sum (fun a _=>pos a) ys)
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have eq : Subtype.val '' (projection F ⁻¹' K) = (K ×ˢ closedBall (0:ℂ) C) ∩ {v | F v=0} := by
    ext v
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨he,by simpa only [mem_closedBall,dist_zero_right] using bound he e.2⟩,e.2⟩
    · rintro ⟨⟨hx,_⟩,h⟩
      exact ⟨⟨v,h⟩,hx,rfl⟩
  rw [eq]
  exact (hK.prod (isCompact_closedBall (0:ℂ) C)).inter_right (isClosed_eq cont continuous_const)

/-- A local graph through each root gives ordinary projection charts. -/
theorem projection_local {X : Type*} [TopologicalSpace X] {F : X × ℂ → ℂ}
    (chart : ∀e : RootSpace F, ∃g : X→ℂ, g e.1.1=e.1.2 ∧
      (∀ᶠ x in 𝓝 e.1.1, ContinuousAt g x ∧ F (x,g x)=0) ∧
      (∀ᶠ v in 𝓝 e.1, F v=0 ↔ g v.1=v.2)) : IsLocalHomeomorph (projection F) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro e
  obtain ⟨g,atE,cont,graph⟩ := chart e
  obtain ⟨U,V,uOpen,ux,vOpen,vw,all⟩ := mem_nhds_prod_iff'.mp graph
  have gc := cont.self_of_nhds.1
  have vmem : g ⁻¹' V ∈ 𝓝 e.1.1 := gc (vOpen.mem_nhds (atE ▸ vw))
  have nb : (U ∩ (g ⁻¹' V)) ∩ {x | ContinuousAt g x ∧ F (x,g x)=0} ∈ 𝓝 e.1.1 :=
    inter_mem (inter_mem (uOpen.mem_nhds ux) vmem) cont
  obtain ⟨W,good,wOpen,wx⟩ := mem_nhds_iff.mp nb
  let D : Set (RootSpace F) := Subtype.val ⁻¹' (W ×ˢ V)
  have dOpen : IsOpen D := (wOpen.prod vOpen).preimage continuous_subtype_val
  let home : D ≃ₜ W := {
    toFun := fun u => ⟨u.1.1.1,u.2.1⟩
    invFun := fun x => ⟨⟨(x,g x),(good x.2).2.2⟩,x.2,(good x.2).1.2⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact (all (a:=u.1.1) ⟨(good u.2.1).1.1,u.2.2⟩).mp u.1.2
    right_inv := fun x => rfl
    continuous_toFun := ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      have cg : Continuous (fun x : W => g x) := continuous_iff_continuousAt.mpr
        (fun x=>(good x.2).2.1.comp continuous_subtype_val.continuousAt)
      exact ((continuous_subtype_val.prodMk cg).subtype_mk _).subtype_mk _
  }
  exact ⟨D,dOpen.mem_nhds ⟨wx,vw⟩,wOpen.isOpenEmbedding_subtypeVal.comp home.isOpenEmbedding⟩

theorem projection_covering {X : Type*} [MetricSpace X] {F : X × ℂ → ℂ}
    (cont : Continuous F)
    (bounds : ∀x : X, ∃M : ℝ, 0≤M ∧ ∀ᶠ y in 𝓝 x, ∀w, F (y,w)=0 → ‖w‖≤M)
    (finitely : ∀x : X, ((projection F) ⁻¹' {x}).Finite)
    (chart : ∀e : RootSpace F, ∃g : X→ℂ, g e.1.1=e.1.2 ∧
      (∀ᶠ x in 𝓝 e.1.1, ContinuousAt g x ∧ F (x,g x)=0) ∧
      (∀ᶠ v in 𝓝 e.1, F v=0 ↔ g v.1=v.2)) : IsCoveringMap (projection F) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (projection_proper cont bounds).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _=>finitely x) (projection_local chart).isLocalHomeomorphOn

end ClosedSimilarity.AlgebraicRoot
