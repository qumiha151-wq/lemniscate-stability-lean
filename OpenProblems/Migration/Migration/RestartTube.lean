import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

open Set
namespace MigrationGeometry.RestartTube

/-- Once every slice in the closed box strictly improves its bound, a
continuous family indexed by a compact set stays strictly inside. -/
theorem compact_first_exit {X : Type*} [TopologicalSpace X] {K : Set X}
    {l r : ℝ} {e : ℝ × X → ℝ} (compact : IsCompact K)
    (cont : ContinuousOn e (Icc l r ×ˢ K))
    (start : ∀ x∈K, e (l,x)<1)
    (improve : ∀ t∈Icc l r, (∀ u∈Ico l t, ∀ x∈K, e (u,x)<1) →
      (∀ x∈K, e (t,x)≤1) → ∀ x∈K, e (t,x)<1) :
    ∀ t∈Icc l r, ∀ x∈K, e (t,x)<1 := by
  intro t ht x hx
  by_contra! bad
  let B := (Icc l r ×ˢ K) ∩ e ⁻¹' Ici 1
  have kB : IsCompact B := cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    (isCompact_Icc.prod compact) 1
  obtain ⟨p,hp,hmin⟩ := kB.exists_isMinOn (show B.Nonempty from ⟨(t,x),⟨ht,hx⟩,bad⟩)
    continuous_fst.continuousOn
  have pt : p.1∈Icc l r := hp.1.1
  have px : p.2∈K := hp.1.2
  have prev : ∀ u∈Ico l p.1, ∀ y∈K, e (u,y)<1 := by
    intro u hu y hy
    by_contra! hu'
    have z : (u,y)∈B := ⟨⟨⟨hu.1,hu.2.le.trans pt.2⟩,hy⟩,hu'⟩
    exact (not_le_of_gt hu.2) (hmin z)
  have inBox : ∀ y∈K, e (p.1,y)≤1 := by
    intro y hy
    by_contra! hb
    have cy : ContinuousOn (fun u=>e (u,y)) (Icc l p.1) :=
      cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu=>⟨⟨hu.1,hu.2.trans pt.2⟩,hy⟩)
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc pt.1 cy (show (1:ℝ)∈Icc (e (l,y)) (e (p.1,y)) from
      ⟨(start y hy).le,hb.le⟩)
    have hu' : u<p.1 := hu.2.lt_of_ne (by intro eq; subst u; exact hb.ne' he)
    exact (prev u ⟨hu.1,hu'⟩ y hy).ne he
  exact (not_lt_of_ge hp.2) (improve p.1 pt prev inBox p.2 px)

/-- At a shrinking interface, the launch coordinate runs from the current
reference (q=0) backward through the earlier launches (q≤1). The same
compact argument then applies forward in physical time to all launches. -/
theorem shrinking_slab {X : Type*} [TopologicalSpace X] {K : Set X}
    {l r : ℝ} (hlr : l≤r) {e : ℝ × (ℝ × X) → ℝ} (compact : IsCompact K)
    (cont : ContinuousOn e (Icc l r ×ˢ (Icc 0 1 ×ˢ K)))
    (reference : ∀ x∈K, e (l,0,x)<1)
    (suffix : ∀ q∈Icc 0 1, (∀ v∈Ico 0 q, ∀ x∈K, e (l,v,x)<1) →
      (∀ x∈K, e (l,q,x)≤1) → ∀ x∈K, e (l,q,x)<1)
    (evolve : ∀ t∈Icc l r, (∀ u∈Ico l t, ∀ z∈Icc 0 1 ×ˢ K, e (u,z)<1) →
      (∀ z∈Icc 0 1 ×ˢ K, e (t,z)≤1) → ∀ z∈Icc 0 1 ×ˢ K, e (t,z)<1) :
    ∀ t∈Icc l r, ∀ q∈Icc 0 1, ∀ x∈K, e (t,q,x)<1 := by
  have ci : ContinuousOn (fun z=>e (l,z)) (Icc 0 1 ×ˢ K) :=
    cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz=>⟨⟨le_rfl,hlr⟩,hz⟩)
  have interface := compact_first_exit compact ci reference suffix
  have inside := compact_first_exit (isCompact_Icc.prod compact) cont
    (fun z hz=>interface z.1 hz.1 z.2 hz.2) evolve
  exact fun t ht q hq x hx=>inside t ht (q,x) ⟨hq,hx⟩

/-- Pull an error on the physical launch triangle 0 ≤ s ≤ t back to the
unit interval by s=t(1-q). This parametrization also covers the vertex. -/
def launch (t q : ℝ) : ℝ := t*(1-q)

theorem launch_range {t : ℝ} (ht : 0≤t) : launch t '' Icc 0 1=Icc 0 t := by
  ext s
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mul_nonneg ht (sub_nonneg.mpr hq.2),
      (mul_le_mul_of_nonneg_left (show 1-q≤1 by linarith [hq.1]) ht).trans_eq (mul_one t)⟩
  · intro hs
    rcases ht.eq_or_lt with h|h
    · subst t
      have hz : s=0 := le_antisymm hs.2 hs.1
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [launch,hz]⟩
    · refine ⟨1-s/t,⟨sub_nonneg.mpr ((div_le_one h).2 hs.2),?_⟩,?_⟩
      · linarith [div_nonneg hs.1 ht]
      · unfold launch
        field_simp
        ring

variable {X : Type*} [TopologicalSpace X]

def slabSafe (K : Set X) (T : ℕ→ℝ) (E : ℕ→ℝ × (ℝ × X)→ℝ) (i : ℕ) : Prop :=
  ∀ t∈Icc (T i) (T (i+1)), ∀ s∈Icc 0 t, ∀ x∈K, E i (t,s,x)<1

abbrev earlier (K : Set X) (T : ℕ→ℝ) (E : ℕ→ℝ × (ℝ × X)→ℝ) (i : ℕ) :=
  ∀ j < i, slabSafe K T E j

/-- Local hypotheses written against the physical start time s. An earlier
slab may have different radii for every component of the error. -/
structure SlabComparison (K : Set X) (T : ℕ→ℝ) (E : ℕ→ℝ × (ℝ × X)→ℝ) (i : ℕ) : Prop where
  nonneg : 0≤T i
  ordered : T i≤T (i+1)
  cont : ContinuousOn (E i) {p | p.1∈Icc (T i) (T (i+1)) ∧ p.2.1∈Icc 0 p.1 ∧ p.2.2∈K}
  reference : ∀ x∈K, E i (T i,T i,x)<1
  suffix : ∀ q∈Icc 0 1, (∀ v∈Ico 0 q, ∀ x∈K, E i (T i,launch (T i) v,x)<1) →
    (∀ x∈K, E i (T i,launch (T i) q,x)≤1) → ∀ x∈K, E i (T i,launch (T i) q,x)<1
  evolve : ∀ t∈Icc (T i) (T (i+1)),
    (∀ u∈Ico (T i) t, ∀ s∈Icc 0 u, ∀ x∈K, E i (u,s,x)<1) →
    (∀ s∈Icc 0 t, ∀ x∈K, E i (t,s,x)≤1) → ∀ s∈Icc 0 t, ∀ x∈K, E i (t,s,x)<1

theorem physical_partition {K : Set X} (compact : IsCompact K)
    (N : ℕ) (T : ℕ→ℝ) (E : ℕ→ℝ × (ℝ × X)→ℝ)
    (comp : ∀ i<N, earlier K T E i → SlabComparison K T E i) :
    ∀ i<N, slabSafe K T E i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have c := comp i hi (fun j hj=>ih j hj (hj.trans hi))
    let R := fun p : ℝ × (ℝ × X) => E i (p.1,launch p.1 p.2.1,p.2.2)
    have hb {u q : ℝ} (hu : T i≤u) (hq : q∈Icc 0 1) : launch u q∈Icc 0 u := by
      rw [←launch_range (c.nonneg.trans hu)]
      exact mem_image_of_mem _ hq
    have cont : ContinuousOn R (Icc (T i) (T (i+1)) ×ˢ (Icc 0 1 ×ˢ K)) := by
      apply c.cont.comp (f := fun p : ℝ × (ℝ × X) => (p.1,launch p.1 p.2.1,p.2.2))
      · apply Continuous.continuousOn; unfold launch; fun_prop
      · intro p hp
        exact ⟨hp.1,hb hp.1.1 hp.2.1,hp.2.2⟩
    have safe := shrinking_slab c.ordered compact cont
      (by simpa only [R,launch,sub_zero,mul_one] using c.reference) c.suffix (by
        intro t ht prior current z hz
        apply c.evolve t ht _ _ (launch t z.1) (hb ht.1 hz.1) z.2 hz.2
        · intro u hu s hs x hx
          rw [←launch_range (c.nonneg.trans hu.1)] at hs
          obtain ⟨q,hq,rfl⟩ := hs
          exact prior u hu (q,x) ⟨hq,hx⟩
        · intro s hs x hx
          rw [←launch_range (c.nonneg.trans ht.1)] at hs
          obtain ⟨q,hq,rfl⟩ := hs
          exact current (q,x) ⟨hq,hx⟩)
    intro t ht s hs x hx
    rw [←launch_range (c.nonneg.trans ht.1)] at hs
    obtain ⟨q,hq,rfl⟩ := hs
    exact safe t ht q hq x hx

end MigrationGeometry.RestartTube
#print axioms MigrationGeometry.RestartTube.physical_partition
