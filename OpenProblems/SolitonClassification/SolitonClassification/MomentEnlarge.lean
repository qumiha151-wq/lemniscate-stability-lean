import SolitonClassification.MomentProof

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {K A : Set (Poly ι)} {p q : Poly ι}

/-- Only addition and nonnegative rational multiples are required.
The intermediate cones need not be closed under multiplication. -/
structure Wedge (K : Set (Poly ι)) : Prop where
  num : ∀ c : ℚ, 0≤c → C c ∈ K
  add : ∀ {p q}, p∈K → q∈K → p+q∈K
  scale : ∀ {p} (c : ℚ), 0≤c → p∈K → C c*p∈K

def coneOf (R : ℚ) (S : Set (Poly ι)) : Set (Poly ι) := {p | Cert R S p}

theorem certified (R : ℚ) (S : Set (Poly ι)) : Wedge (coneOf R S) :=
  ⟨fun _ => Cert.number _,fun a b => Cert.add a b,fun c => Cert.scale c⟩

def enlarge (K : Set (Poly ι)) (p : Poly ι) :=
  {q | ∃ c : ℚ, 0≤c ∧ q-C c*p∈K}

theorem old_mem (p : Poly ι) (h : q∈K) : q∈enlarge K p :=
  ⟨0,le_rfl,by simpa⟩

namespace Wedge

theorem zero (w : Wedge K) : 0∈K := by simpa using w.num 0 le_rfl
theorem one (w : Wedge K) : 1∈K := by simpa using w.num 1 zero_le_one

theorem new_mem (w : Wedge K) (p : Poly ι) : p ∈ enlarge K p :=
  ⟨1,zero_le_one,by simp [w.zero]⟩

theorem extension (w : Wedge K) (p : Poly ι) : Wedge (enlarge K p) := by
  refine ⟨fun c h => old_mem _ (w.num c h),?_,?_⟩
  · rintro a b ⟨x,hx,k⟩ ⟨y,hy,l⟩
    refine ⟨x+y,add_nonneg hx hy,?_⟩
    rw [map_add,add_mul,add_sub_add_comm]
    exact w.add k l
  · rintro a r hr ⟨x,hx,k⟩
    refine ⟨r*x,mul_nonneg hr hx,?_⟩
    rw [map_mul,mul_assoc,←mul_sub]
    exact w.scale r hr k

theorem recover (w : Wedge K) (h : (-(1:Poly ι))∉K)
    (e : (-(1:Poly ι))∈enlarge K p) : -p∈K := by
  obtain ⟨c,hc,m⟩ := e
  have d : c≠0 := by
    intro g
    subst c
    exact h (by simpa using m)
  have a := w.add w.one m
  rw [←add_sub_assoc,add_neg_cancel,zero_sub] at a
  have b := w.scale c⁻¹ (inv_nonneg.mpr hc) a
  rwa [mul_neg,←mul_assoc,←map_mul,inv_mul_cancel₀ d,map_one,one_mul] at b

theorem total (w : Wedge K) (h : (-(1:Poly ι))∉K) :
    ∃ T : Set (Poly ι), K ⊆ T ∧ Wedge T ∧ -1∉T ∧ ∀ p, p∈T ∨ -p∈T := by
  let U := {T : Set (Poly ι) | K ⊆ T ∧ Wedge T ∧ -1∉T}
  have z : ∃ T, Maximal (fun t => t∈U) T := by
    refine zorn_subset U ?_
    intro F sub chain
    rcases F.eq_empty_or_nonempty with rfl|⟨B,hB⟩
    · exact ⟨K,⟨Subset.rfl,w,h⟩,fun _ => False.elim⟩
    have s : ∀ T∈F, K ⊆ T ∧ Wedge T ∧ -1∉T := fun _ ht => sub ht
    have l : K ⊆ ⋃₀ F := (s B hB).1.trans (subset_sUnion_of_mem hB)
    refine ⟨⋃₀ F,⟨l,⟨fun c hc => l (w.num c hc),?_,?_⟩,?_⟩,
      fun _ ht => subset_sUnion_of_mem ht⟩
    · rintro a b ⟨V,hV,ha⟩ ⟨W,hW,hb⟩
      rcases chain.total hV hW with g|g
      · exact ⟨W,hW,(s W hW).2.1.add (g ha) hb⟩
      · exact ⟨V,hV,(s V hV).2.1.add ha (g hb)⟩
    · rintro a c hc ⟨V,hV,ha⟩
      exact ⟨V,hV,(s V hV).2.1.scale c hc ha⟩
    · rintro ⟨V,hV,g⟩
      exact (s V hV).2.2 g
  obtain ⟨T,⟨l,g,r⟩,maximal⟩ := z
  refine ⟨T,l,g,r,fun p => ?_⟩
  by_cases e : -1∈enlarge T p
  · exact Or.inr (g.recover r e)
  · have t : T ⊆ enlarge T p := fun _ a => old_mem _ a
    exact Or.inl (maximal ⟨l.trans t,g.extension p,e⟩ t (g.new_mem p))

end Wedge

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Wedge.extension
#print axioms ClosedSimilarity.ShapeMoments.Wedge.recover
#print axioms ClosedSimilarity.ShapeMoments.Wedge.total
