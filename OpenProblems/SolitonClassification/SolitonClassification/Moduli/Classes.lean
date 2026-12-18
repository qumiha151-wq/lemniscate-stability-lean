import SolitonClassification.Moduli.Charts

/-! # Geometric bijections and the compact energy spectrum -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

theorem unique_by_parameters {I X : Type} {F : I → X} {D : Set X}
    (inside : ∀ i,F i∈D) (inj : Function.Injective F)
    (onto : ∀ x∈D,∃ i,F i=x) (P : X → Prop) :
    (∃! x,x∈D ∧ P x) ↔ ∃! i,P (F i) := by
  constructor
  · rintro ⟨x,⟨h,j⟩,u⟩
    obtain ⟨i,rfl⟩ := onto x h
    exact ⟨i,j,fun l e => inj (u _ ⟨inside l,e⟩)⟩
  · rintro ⟨i,h,u⟩
    refine ⟨_,⟨inside i,h⟩,?_⟩
    rintro x ⟨j,l⟩
    obtain ⟨s,rfl⟩ := onto x j
    exact congrArg F (u s l)

namespace ShellTable

theorem reindex {S : Set Signature} (A : ShellTable S) (P : Signature → Prop) :
    (∃! p,p∈S ∧ P p) ↔ ∃! r,P (A.value r) :=
  unique_by_parameters A.inside_value A.injective (fun p h => (A.complete p h).exists) P

theorem directed (A : ShellTable {p | Canonical p}) (c : ClosedUnitFrenetCurve) :
    Images.SelfSimilar c ↔ ∃! r,Describes (A.value r) c :=
  (all_shapes c).trans (A.reindex (fun p => Describes p c))

theorem recurring (A : ShellTable {p | Canonical p}) (c : ClosedUnitFrenetCurve) :
    Images.Recurs c ↔ ∃! r,Describes (A.value r) c :=
  (all_recurring c).trans (A.reindex (fun p => Describes p c))

theorem every_input (A : ShellTable {p | Canonical p}) (r : A.Input) :
    ∃ c : ClosedUnitFrenetCurve, c.period=A.value r 0 ∧
      (∀ t, c.x t=route (A.value r) t .x ∧ c.y t=route (A.value r) t .y ∧
        c.tx t=route (A.value r) t .tx ∧ c.ty t=route (A.value r) t .ty ∧
        c.k t=route (A.value r) t .k ∧ c.v t=route (A.value r) t .v) ∧
      Images.SelfSimilar c ∧ Describes (A.value r) c :=
  produces (A.inside_value r)

theorem cut_injective {S : Set Signature} (A : ShellTable S)
    (h : ∀ p∈S,prime p) :
    Function.Injective (fun r => Shooting.cut (A.value r)) := by
  intro r u i
  change Shooting.cut (A.value r)=Shooting.cut (A.value u) at i
  have b : Primitive (Shooting.cut (A.value u)) (A.value r 0) := by
    rw [←i];exact h _ (A.inside_value r)
  have l : A.value r 0=A.value u 0 := IsLeast.unique b (h _ (A.inside_value u))
  apply A.injective
  calc
    _ = attach (Shooting.cut (A.value r)) (A.value r 0) := (attach_cut _).symm
    _ = attach (Shooting.cut (A.value u)) (A.value u 0) := by rw [i,l]
    _ = _ := attach_cut _

theorem oriented (B : ShellTable base) (c : ClosedUnitFrenetCurve) :
    Images.SelfSimilar c ↔ ∃! r,Traverses (Shooting.cut (B.value r)) c := by
  have onto (q : Quad) (h : Effective q) : ∃ r,Shooting.cut (B.value r)=q := by
    obtain ⟨L,d,_⟩ := shortest h
    have p : prime (attach q L) := by rw [prime,cut_attach];exact d
    obtain ⟨j,e,_⟩ := B.complete _ p
    exact ⟨j,by rw [e,cut_attach]⟩
  exact (four_numbers c).trans (unique_by_parameters (D:={q | Effective q})
    (F:=fun r => Shooting.cut (B.value r)) (fun r => base_effective (B.inside_value r))
    (B.cut_injective (fun _ e => e)) onto (fun q => Traverses q c))

theorem pictures (C : ShellTable portraits) (S : Set ℂ) :
    realized S ↔ ∃! r,Related (drawing (C.value r)) S :=
  (drawing_onto S).trans (C.reindex (fun p => Related (drawing p) S))

theorem every_picture (C : ShellTable portraits) (r : C.Input) :
    realized (drawing (C.value r)) :=
  image_real (prime_canonical (C.inside_value r).1)

theorem unrepeated (C : ShellTable portraits) (r s : C.Input) :
    Related (drawing (C.value r)) (drawing (C.value s)) ↔ r=s :=
  (separate (C.inside_value r) (C.inside_value s)).trans C.injective.eq_iff

theorem intrinsic (C : ShellTable portraits) (c : ClosedUnitFrenetCurve) :
    Images.SelfSimilar c ↔ ∃! r,LiesIn c (Shooting.cut (C.value r)) := by
  have onto (q : Quad) (h : ImageDomain q) : ∃ r,Shooting.cut (C.value r)=q := by
    obtain ⟨L,d,_⟩ := shortest h.1.1
    have p : attach q L∈portraits := by
      rw [portraits,mem_ofPred_eq,prime,cut_attach];exact ⟨d,h⟩
    obtain ⟨j,e,_⟩ := C.complete _ p
    exact ⟨j,by rw [e,cut_attach]⟩
  exact (from_image_alone c).trans (unique_by_parameters (D:={q | ImageDomain q})
    (F:=fun r => Shooting.cut (C.value r)) (fun r => (C.inside_value r).2)
    (C.cut_injective (fun _ e => e.1)) onto (LiesIn c))

end ShellTable

/-- Each of the three tables uses one fixed list of labels for all
lengths. The first includes traversal multiplicity in the signature.
The second keeps primitive direction and the third records images. -/
theorem table_classification (A : ShellTable {p | Canonical p})
    (B : ShellTable base) (C : ShellTable portraits) :
    (∀ p,Canonical p ↔ ∃! r,A.value r=p) ∧
    (∀ c,Images.SelfSimilar c ↔ ∃! r,Describes (A.value r) c) ∧
    (∀ c,Images.Recurs c ↔ ∃! r,Describes (A.value r) c) ∧
    (∀ c,Images.SelfSimilar c ↔ ∃! r,Traverses (Shooting.cut (B.value r)) c) ∧
    (∀ S,realized S ↔ ∃! r,Related (drawing (C.value r)) S) ∧
    (∀ r,realized (drawing (C.value r))) ∧
    (∀ r s,Related (drawing (C.value r)) (drawing (C.value s)) ↔ r=s) ∧
    (∀ c,Images.SelfSimilar c ↔ ∃! r,LiesIn c (Shooting.cut (C.value r))) :=
  ⟨A.membership,A.directed,A.recurring,B.oriented,C.pictures,C.every_picture,
    C.unrepeated,C.intrinsic⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

theorem energies_compact (B : ℝ) : IsCompact (energies B) := by
  let S := sublevel {p | Canonical p} B
  have t : S ⊆ {p : Signature | Canonical p ∧ p 0≤B+1} :=
    fun _ e => ⟨e.1,(length_estimate e.1).trans (add_le_add_left e.2 _)⟩
  have k := ((band_bounded _).subset t).isCompact_closure
  suffices u : energies B=action '' closure S from
    u.symm ▸ k.image action_analytic.continuous
  apply le_antisymm
  · rw [energies_eq];exact image_mono subset_closure
  rintro x ⟨p,i,rfl⟩
  have h := band_limit (closure_mono t i)
  have c : closure S ⊆ {q | action q≤B} :=
    closure_minimal (fun _ e => e.2) (isClosed_le action_analytic.continuous continuous_const)
  obtain ⟨m,a,rfl⟩ := realizes h.1 h.2
  exact ⟨c i,m.curve,Images.marked_flow m,
    (action_intrinsic h ((normalized_iff a).mpr (Similar.refl m))).symm⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

/-- Local finiteness of the energy spectrum, with both endpoints
attained by actual self-similar curves. Degenerate intervals are allowed. -/
theorem compact_spectrum (B : ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (l r : ι → ℝ),
      (∀ i,l i≤r i) ∧ energies B=⋃ i,Icc (l i) (r i) := by
  have k := energies_compact B
  obtain ⟨ι,d,A,h,v,_⟩ := directed_tests.tile_sublevel B
  let K (i : ι) := closure (action '' A i)
  have m (i : ι) : action '' A i ⊆ energies B := by
    rw [energies_eq];exact image_mono fun p e => (v p).mpr ⟨i,e⟩
  have q (i : ι) : K i ⊆ energies B := closure_minimal (m i) k.isClosed
  have u (i : ι) := (k.closure_of_subset (m i)).isLeast_sInf
    (((h i).nonempty.image action).mono subset_closure)
  have w (i : ι) := (k.closure_of_subset (m i)).isGreatest_sSup
    (((h i).nonempty.image action).mono subset_closure)
  have e (i : ι) : Icc (sInf (K i)) (sSup (K i))=K i :=
    le_antisymm (((h i).connected.image action action_analytic.continuous.continuousOn).closure.ordConnected.out
      (u i).1 (w i).1) fun _ t => ⟨(u i).2 t,(w i).2 t⟩
  refine ⟨ι,d,fun i => sInf (K i),fun i => sSup (K i),fun i => (u i).2 (w i).1,?_⟩
  simp only [e]
  refine le_antisymm ?_ (iUnion_subset q)
  rw [energies_eq]
  rintro x ⟨p,j,rfl⟩
  obtain ⟨i,b⟩ := (v p).mp j
  exact mem_iUnion.mpr ⟨i,subset_closure ⟨p,b,rfl⟩⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.unique_by_parameters
#print axioms ClosedSimilarity.Preparation.ShellTable.reindex
#print axioms ClosedSimilarity.Preparation.ShellTable.directed
#print axioms ClosedSimilarity.Preparation.ShellTable.recurring
#print axioms ClosedSimilarity.Preparation.ShellTable.every_input
#print axioms ClosedSimilarity.Preparation.ShellTable.cut_injective
#print axioms ClosedSimilarity.Preparation.ShellTable.oriented
#print axioms ClosedSimilarity.Preparation.ShellTable.pictures
#print axioms ClosedSimilarity.Preparation.ShellTable.every_picture
#print axioms ClosedSimilarity.Preparation.ShellTable.unrepeated
#print axioms ClosedSimilarity.Preparation.ShellTable.intrinsic
#print axioms ClosedSimilarity.Preparation.table_classification
#print axioms ClosedSimilarity.Preparation.energies_compact
#print axioms ClosedSimilarity.Preparation.compact_spectrum
