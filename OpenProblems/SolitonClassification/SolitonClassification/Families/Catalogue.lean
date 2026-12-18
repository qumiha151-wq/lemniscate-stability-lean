import SolitonClassification.Families.Faces

/-! # A countable list of open unit cubes -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {d : ℕ} {k : GridIndex d} {S : Finset (Fin d)}
    {x : Space d} {y : Space (Fintype.card (↥S))}

theorem read_mem (h : x∈face k S) : read k S x∈cube (Fintype.card (↥S)) := by
  intro j
  let i := (index S).symm j
  have u := (in_cell h.1 i).2
  have l := (free_iff h i).mp i.2
  change (2:ℝ)^k.1*x i-k.2 i ∈ Ioo (0:ℝ) 1
  exact ⟨sub_pos.mpr l,by linarith only [u]⟩

theorem put_read (h : x∈face k S) : put k S (read k S x)=x := by
  funext i
  have p : (2:ℝ)^k.1≠0 := by positivity
  unfold put
  rw [div_eq_iff p]
  split
  · simp only [read,Equiv.symm_apply_apply];ring
  · rename_i ni
    have q := le_of_not_gt (mt (free_iff h i).mpr ni)
    linarith only [(in_cell h.1 i).1,q]

theorem read_put (k : GridIndex d) (S : Finset (Fin d)) (y : Space (Fintype.card (↥S))) :
    read k S (put k S y)=y := by
  funext j
  have p : (2:ℝ)^k.1≠0 := by positivity
  simp only [read,put,dif_pos ((index S).symm j).2,
    mul_div_cancel₀ _ p,add_sub_cancel_left]
  exact congrArg y ((index S).apply_symm_apply j)

theorem put_mem (k : GridIndex d) (h : y∈cube (Fintype.card (↥S))) : put k S y ∈ face k S := by
  have p : (2:ℝ)^k.1≠0 := by positivity
  constructor
  · funext i
    apply Int.floor_eq_iff.mpr
    simp only [put,mul_div_cancel₀ _ p]
    split
    · rename_i j
      obtain ⟨l,u⟩ := h (index S ⟨i,j⟩)
      constructor <;> linarith
    · simp
  · ext i
    simp only [free,Finset.mem_filter,Finset.mem_univ,true_and,put,mul_div_cancel₀ _ p]
    split
    · rename_i j
      exact iff_of_true (lt_add_of_pos_right _ (h _).1) j
    · rename_i j;simp [j]

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Every real input is free in the unit interval. A point is a chart
with no inputs. The readout extends analytically to the ambient space. -/
structure Patch (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dim : ℕ
  bound : dim ≤ n
  param : Space dim → E
  decode : E → Space dim
  analytic : AnalyticOnNhd ℝ param (cube dim)
  inverse : ContDiff ℝ ω decode
  recover : ∀ x∈cube dim,decode (param x)=x

def Piece (n : ℕ) (s : Set E) := ∃ p : Patch n E,p.param '' cube p.dim=s

theorem Patch.inj (p : Patch n E) : InjOn p.param (cube p.dim) := by
  intro x hx y hy e
  exact (p.recover x hx).symm.trans ((congrArg p.decode e).trans (p.recover y hy))

theorem Patch.reaches (p : Patch n E) : (p.param '' cube p.dim).Nonempty := by
  exact ⟨_,fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩,rfl⟩

theorem face_range {d : ℕ} (k : GridIndex d) (S : Finset (Fin d)) :
    put k S '' cube (Fintype.card (↥S))=face k S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact put_mem k hy
  · exact fun h => ⟨_,read_mem h,put_read h⟩

theorem free_count {d : ℕ} (S : Finset (Fin d)) : Fintype.card (↥S) ≤ d := by
  simpa using Fintype.card_le_of_injective (fun i : (↥S) => (i:Fin d)) Subtype.val_injective

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d : ℕ}
    {U : Set (Space d)} {f : Space d → E} {p : E →L[ℝ] Space d}

theorem transfer (i : d ≤ n) (a : AnalyticOnNhd ℝ f U) (k : ∀ x∈U,p (f x)=x)
    {j : GridIndex d} {S : Finset (Fin d)} (e : face j S ⊆ U) :
    Piece n (f '' face j S) := by
  have m : MapsTo (put j S) (cube (Fintype.card (↥S))) U := fun _ x => e (put_mem j x)
  let q : Patch n E := {
    dim := Fintype.card (↥S)
    bound := (free_count S).trans i
    param := f ∘ put j S
    decode := read j S ∘ p
    analytic := a.comp (fun _ _ => (put_an j S).contDiffAt.analyticAt) m
    inverse := (read_an j S).comp p.contDiff
    recover := by
      intro x hx
      simp only [Function.comp_apply,k _ (m hx),read_put] }
  refine ⟨q,?_⟩
  change (f ∘ put j S) '' cube (Fintype.card (↥S))=_
  rw [←face_range j S,Set.image_image]
  rfl

theorem Block.pieces {s : Set E} (z : Block n s) : Split (Piece n) s := by
  obtain ⟨d,h,V,g,r,o,b,m,rfl⟩ := z
  have a : Split (fun t => ∃ j S,t=face j S) V := by
    apply (disjoint_grid o).bind
    rintro _ _ ⟨j,rfl⟩
    exact (face_split j).mono (by rintro _ _ ⟨S,rfl⟩;exact ⟨j,S,rfl⟩)
  have i : InjOn g V := fun x u y v e =>
    (m x u).symm.trans ((congrArg r e).trans (m y v))
  apply a.image i
  rintro _ sub ⟨j,S,rfl⟩
  exact transfer h b m sub

theorem Atlas.pieces {s : Set E} (z : Atlas n s) : Split (Piece n) s :=
  z.bind (fun _ _ t => t.pieces)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

/-- A disjoint list of full open cubes, with their analytic parametrizations. -/
structure Catalogue (n : ℕ) (s : Set E) where
  Index : Type
  count : Countable Index
  chart : Index → Patch n E
  range : ∀ y,y∈s ↔ ∃ i,y∈(chart i).param '' cube (chart i).dim
  disjoint : ∀ y i j,y∈(chart i).param '' cube (chart i).dim →
    y∈(chart j).param '' cube (chart j).dim → i=j

theorem Atlas.catalogue (a : Atlas n s) : Nonempty (Catalogue n s) := by
  obtain ⟨ι,c,b,h,g,l⟩ := a.pieces
  unfold Piece at h
  choose p r using h
  refine ⟨⟨ι,c,p,?_,?_⟩⟩
  · intro y;simp only [r];exact g y
  · intro y i j;rw [r i,r j];exact l trivial y i j

namespace Catalogue
variable (A : Catalogue n s)

def Input := Σ i : A.Index,{x : Space (A.chart i).dim // x∈cube (A.chart i).dim}
def value (q : A.Input) := (A.chart q.1).param q.2.1

theorem inside (q : A.Input) : A.value q∈s :=
  (A.range _).mpr ⟨q.1,q.2.1,q.2.2,rfl⟩

theorem onto (y : E) (h : y∈s) : ∃ q : A.Input,A.value q=y := by
  obtain ⟨i,x,hx,e⟩ := (A.range _).mp h
  exact ⟨⟨i,x,hx⟩,e⟩

theorem injective : Function.Injective A.value := by
  rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
  have e := A.disjoint _ i j ⟨x,hx,h⟩ ⟨y,hy,rfl⟩
  subst j
  have t := (A.chart i).inj hx hy h
  subst y
  rfl

end Catalogue

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.put_read
#print axioms ClosedSimilarity.Families.read_put
#print axioms ClosedSimilarity.Families.put_mem
#print axioms ClosedSimilarity.Families.Patch.inj
#print axioms ClosedSimilarity.Families.face_range
#print axioms ClosedSimilarity.Families.Block.pieces
#print axioms ClosedSimilarity.Families.Atlas.pieces
#print axioms ClosedSimilarity.Families.Atlas.catalogue
#print axioms ClosedSimilarity.Families.Catalogue.onto
#print axioms ClosedSimilarity.Families.Catalogue.injective
