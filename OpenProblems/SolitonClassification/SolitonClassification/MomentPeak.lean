import SolitonClassification.MomentCone

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} {K T : Set (α → ℝ)}

/-- A closed face for pointwise linear combinations. -/
structure Face (K T : Set (α → ℝ)) : Prop where
  nonempty : T.Nonempty
  closed : IsClosed T
  subset : T ⊆ K
  split : ∀ x ∈ T, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0<a → 0<b → a+b=1 →
      (∀ i, x i = a*y i + b*z i) → y∈T ∧ z∈T

theorem Face.full (h : IsCompact K) (e : K.Nonempty) : Face K K :=
  ⟨e,h.isClosed,Subset.rfl,fun _ _ _ y _ z _ _ _ _ _ _ => ⟨y,z⟩⟩

theorem Face.maximum (f : Face K T) (k : IsCompact K) (i : α) :
    ∃ u, Face K {x ∈ T | x i = u} ∧ ∀ x ∈ T, x i ≤ u := by
  obtain ⟨x,h,m⟩ := (k.of_isClosed_subset f.closed f.subset).exists_isMaxOn
    f.nonempty (continuous_apply i).continuousOn
  refine ⟨x i,⟨⟨x,h,rfl⟩,f.closed.inter (isClosed_eq (continuous_apply i) continuous_const),
    fun y hy => f.subset hy.1,?_⟩,fun y hy => m hy⟩
  rintro w ⟨hw,e⟩ y hy z hz a b ha hb one sum
  obtain ⟨u,v⟩ := f.split w hw y hy z hz a b ha hb one sum
  have left := mul_nonneg ha.le (sub_nonneg.mpr (m u))
  have right := mul_nonneg hb.le (sub_nonneg.mpr (m v))
  have eq : a*(x i-y i) + b*(x i-z i)=0 := by
    linear_combination one * (x i) + sum i - e
  have l : a*(x i-y i)=0 := by linarith
  have r : b*(x i-z i)=0 := by linarith
  exact ⟨⟨u,(sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left ha.ne')).symm⟩,
    ⟨v,(sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left hb.ne')).symm⟩⟩

theorem Face.minimal (k : IsCompact K) (e : K.Nonempty) :
    ∃ T, Minimal (Face K) T := by
  refine zorn_superset {T | Face K T} ?_
  intro C sub chain
  obtain rfl|non := C.eq_empty_or_nonempty
  · exact ⟨K,Face.full k e,fun _ => False.elim⟩
  have hs : ∀ t ∈ C, Face K t := fun _ h => sub h
  have ne : Nonempty (↥C) := non.to_subtype
  have dir : DirectedOn (· ⊇ ·) C := by
    intro s h t g
    rcases chain.total h g with st|ts
    · exact ⟨s,h,Subset.rfl,st⟩
    · exact ⟨t,g,ts,Subset.rfl⟩
  have all := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed dir
    (fun _ h => (hs _ h).nonempty)
    (fun _ h => k.of_isClosed_subset (hs _ h).closed (hs _ h).subset)
    (fun _ h => (hs _ h).closed)
  obtain ⟨s,r⟩ := non
  refine ⟨⋂₀ C,⟨all,isClosed_sInter (fun _ h => (hs _ h).closed),
    (sInter_subset_of_mem r).trans (hs s r).subset,?_⟩,fun _ h => sInter_subset_of_mem h⟩
  intro x hx y hy z hz a b ha hb one sum
  have g := fun t ht => (hs t ht).split x (mem_sInter.mp hx t ht) y hy z hz a b ha hb one sum
  exact ⟨mem_sInter.mpr (fun t ht => (g t ht).1),mem_sInter.mpr (fun t ht => (g t ht).2)⟩

/-- Coordinate separation gives singleton faces, also for an uncountable index. -/
theorem Face.point (k : IsCompact K) (e : K.Nonempty) : ∃ x, Face K {x} := by
  obtain ⟨T,h⟩ := Face.minimal k e
  obtain ⟨x,hx⟩ := h.prop.nonempty
  have unique (y) (hy : y∈T) : y=x := by
    funext i
    obtain ⟨m,f,_⟩ := h.prop.maximum k i
    have g : T ⊆ {x ∈ T | x i = m} := h.2 f (T.sep_subset _)
    exact (g hy).2.trans (g hx).2.symm
  exact ⟨x,(eq_singleton_iff_unique_mem.mpr ⟨hx,unique⟩ : T={x}) ▸ h.prop⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Face.maximum
#print axioms ClosedSimilarity.ShapeMoments.Face.point
