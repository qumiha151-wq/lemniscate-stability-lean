import SolitonClassification.Families.Period

/-! # Classifying directed immersions -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

open Images

/-- A primitive chart label, its free entries, and the extra number
of traversals. Zero in the last field means the primitive immersion. -/
abbrev Directed (A : Catalogue 4 base) := A.Input × ℕ

def code (A : Catalogue 4 base) (r : Directed A) :=
  repeatCode (A.value r.1) (r.2+1)

theorem code_valid (A : Catalogue 4 base) (r : Directed A) : Canonical (code A r) :=
  repeat_canonical (A.inside r.1) _ (Nat.succ_pos _)

theorem code_injective (A : Catalogue 4 base) : Function.Injective (code A) := by
  intro r s h
  obtain ⟨u,v⟩ := repeat_injective (p:=A.value r.1) (q:=A.value s.1)
    (m:=r.2+1) (n:=s.2+1) (A.inside _) (A.inside _) h
  exact Prod.ext (A.injective u) (Nat.succ.inj v)

theorem code_onto (A : Catalogue 4 base) {p : Signature} (h : Canonical p) :
    ∃ r,code A r=p := by
  obtain ⟨q,n,a,k,d⟩ := decompose h
  obtain ⟨j,rfl⟩ := A.onto q a
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
  exact ⟨(j,m),d⟩

theorem directed (A : Catalogue 4 base) (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! r : Directed A,Describes (code A r) c := by
  constructor
  · intro h
    obtain ⟨p,⟨k,b⟩,w⟩ := (all_shapes c).mp h
    obtain ⟨r,rfl⟩ := code_onto A k
    exact ⟨r,b,fun s j => code_injective A (w _ ⟨code_valid A s,j⟩)⟩
  · rintro ⟨r,h,_⟩
    exact gives_flow (code_valid A r) h

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

open Images

theorem unique_basic {S : Set Signature} (p : ∀ z∈S,prime z)
    (A : Catalogue 4 S) :
    Function.Injective (fun r => Shooting.cut (A.value r)) := by
  intro r u i;dsimp only at i
  have b : Primitive (Shooting.cut (A.value u)) (A.value r 0) := by
    rw [←i];exact p _ (A.inside r)
  have l : A.value r 0=A.value u 0 := IsLeast.unique b (p _ (A.inside u))
  apply A.injective
  calc
    _ = attach (Shooting.cut (A.value r)) (A.value r 0) := (attach_cut _).symm
    _ = attach (Shooting.cut (A.value u)) (A.value u 0) := by rw [i,l]
    _ = _ := attach_cut _

theorem base_effective {p : Signature} (h : prime p) :
    Effective (Shooting.cut p) := ⟨p 0,h.1⟩

theorem base_onto (A : Catalogue 4 base) {q : Quad} (h : Effective q) :
    ∃ r,Shooting.cut (A.value r)=q := by
  obtain ⟨L,d,_⟩ := shortest h
  have p : prime (attach q L) := by rw [prime,cut_attach];exact d
  obtain ⟨j,e⟩ := A.onto _ p
  exact ⟨j,by rw [e,cut_attach]⟩

theorem oriented (A : Catalogue 4 base) (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! r : A.Input,Traverses (Shooting.cut (A.value r)) c := by
  constructor
  · intro h
    obtain ⟨q,⟨j,l⟩,e⟩ := (four_numbers c).mp h
    obtain ⟨r,rfl⟩ := base_onto A j
    exact ⟨r,l,fun i t => unique_basic (fun _ a => a) A
      (e _ ⟨base_effective (A.inside i),t⟩)⟩
  · rintro ⟨r,t,_⟩;exact complete_quad (base_effective (A.inside r)) t

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E → Quad}

theorem tame_toLex_lt (d : ContDiff ℝ ω x) (b : ContDiff ℝ ω y) :
    Tame {z | toLex (x z)<toLex (y z)} := by
  have h (i : Fin 4) : Tame {z | (∀ j < i,x z j=y z j) ∧ x z i<y z i} :=
    (Tame.conjunction (p:=fun j z => x z j=y z j) (finite_Iio i)
      (fun j => Tame.equal (contDiff_pi.mp d j) (contDiff_pi.mp b j))).and
      (Tame.lt (contDiff_pi.mp d _) (contDiff_pi.mp b _))
  exact Tame.disjunction (p:=fun i z => (∀ j < i,x z j=y z j) ∧ x z i<y z i) h

theorem tame_toLex (d : ContDiff ℝ ω x) (b : ContDiff ℝ ω y) :
    Tame {z | toLex (x z)≤toLex (y z)} := by
  have k : Tame {z | ∀ i∈(univ : Set (Fin 4)),x z i=y z i} :=
    Tame.conjunction (p:=fun j z => x z j=y z j) (finite_univ)
      (fun j => Tame.equal (contDiff_pi.mp d j) (contDiff_pi.mp b j))
  convert (tame_toLex_lt d b).union k using 1
  ext z;simp only [mem_ofPred_eq,mem_union,mem_univ,forall_const,le_iff_lt_or_eq]
  exact or_congr Iff.rfl (by simp [funext_iff])

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

theorem lex_from_above {x y : Quad} (h : Above x y) : toLex y ≤ toLex x := by
  obtain ⟨e,j,k⟩ := h
  rcases j.eq_or_lt with i|i
  · obtain ⟨b,d⟩ := k i
    rcases b.eq_or_lt with a|a
    · rcases (d a).eq_or_lt with l|l
      · have t : y=x := by funext m;fin_cases m <;> first | exact e | exact i | exact a | exact l
        rw [t]
      · apply le_of_lt
        change ∃ m : Fin 4,(∀ j < m,y j=x j) ∧ y m<x m
        refine ⟨3,?_,l⟩
        intro m r
        fin_cases m <;> first | exact e | exact i | exact a | contradiction
    · apply le_of_lt
      change ∃ m : Fin 4,(∀ j < m,y j=x j) ∧ y m<x m
      refine ⟨2,?_,a⟩
      intro m r
      fin_cases m <;> first | exact e | exact i | contradiction
  · apply le_of_lt
    change ∃ m : Fin 4,(∀ j < m,y j=x j) ∧ y m<x m
    refine ⟨1,?_,i⟩
    intro m r
    fin_cases m <;> first | exact e | contradiction

theorem canonical_option {p : Signature} (h : Canonical p) :
    Shooting.cut p∈options p := by
  rw [options_exact h]
  exact ⟨⟨p 0,by rwa [attach_cut]⟩,Related.refl _⟩

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.code_injective
#print axioms ClosedSimilarity.Families.code_onto
#print axioms ClosedSimilarity.Families.directed
#print axioms ClosedSimilarity.Families.unique_basic
#print axioms ClosedSimilarity.Families.oriented
#print axioms ClosedSimilarity.Families.tame_toLex
#print axioms ClosedSimilarity.Families.lex_from_above
#print axioms ClosedSimilarity.Families.canonical_option
