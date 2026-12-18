import SolitonClassification.Families.Deformation

/-! # Free analytic parameters for closed self-similar curves -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

def segmentAt (x y : E) (t : ℝ) := (1-t) • x+t • y

theorem segment_an (x y : E) : ContDiff ℝ ω (segmentAt x y) := by
  unfold segmentAt;fun_prop

theorem segment_inj {x y : E} (e : x≠y) : Function.Injective (segmentAt x y) := by
  intro t u h
  have k : (t-u) • (x-y)=0 := by
    calc
      _ = segmentAt x y u-segmentAt x y t := by unfold segmentAt;module
      _ = 0 := sub_eq_zero.mpr h.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr e))

theorem cube_stay {d : ℕ} {x y : Space d} (a : x∈cube d) (b : y∈cube d)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : segmentAt x y t∈cube d := by
  intro i
  exact convex_Ioo (0:ℝ) 1 (a i) (b i) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}

def joinIn (s : Set E) (p q : E) := p=q ∨
    ∃ f : ℝ → E,AnalyticOnNhd ℝ f (Icc (0:ℝ) 1) ∧ f 0=p ∧ f 1=q ∧
      MapsTo f (Icc (0:ℝ) 1) s ∧ InjOn f (Icc (0:ℝ) 1)

theorem join_block (P : Patch n E) (h : ∀ x∈cube P.dim,P.param x∈s)
    {x y : Space P.dim} (a : x∈cube P.dim) (b : y∈cube P.dim) :
    joinIn s (P.param x) (P.param y) := by
  by_cases k : x=y
  · exact Or.inl (congrArg _ k)
  refine Or.inr ⟨P.param ∘ segmentAt x y,?_,?_,?_,?_,?_⟩
  · exact fun _ j => (P.analytic _ (cube_stay a b j)).comp
      (segment_an x y).contDiffAt.analyticAt
  · simp [segmentAt]
  · simp [segmentAt]
  · exact fun _ j => h _ (cube_stay a b j)
  · exact fun _ i _ j t => segment_inj k (P.inj (cube_stay a b i) (cube_stay a b j) t)

theorem Catalogue.marks (A : Catalogue n s) :
    ∃ D : Set E,D.Countable ∧ D ⊆ s ∧ ∀ p∈s,∃ q∈D,joinIn s p q := by
  have := A.count
  have a (i : A.Index) : (fun _ => 1/2)∈cube (A.chart i).dim :=
    fun _ => ⟨by norm_num,by norm_num⟩
  refine ⟨_,countable_range (fun i => (A.chart i).param (fun _ => 1/2)),?_,?_⟩
  · rintro _ ⟨i,rfl⟩;exact A.inside ⟨i,_,a i⟩
  · intro p hp
    obtain ⟨i,x,hx,rfl⟩ := (A.range p).mp hp
    exact ⟨_,⟨i,rfl⟩,join_block (A.chart i) (fun z hz => A.inside ⟨i,z,hz⟩) hx (a i)⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
/-- A countable list of representative points suffices up to analytic
deformation, with no repeated image along each nonconstant segment. -/
theorem representatives :
    ∃ D : Set Signature,D.Countable ∧ D ⊆ portraits ∧
    ∀ S,realized S → ∃ p∈portraits,Related (drawing p) S ∧
      ∃ q∈D,p=q ∨
      ∃ (f : ℝ → Signature) (m : ℤ),AnalyticOnNhd ℝ f (Icc (0:ℝ) 1) ∧
        f 0=p ∧ f 1=q ∧
        (∀ t∈Icc (0:ℝ) 1,f t∈portraits ∧ total (f t)=m*(2*Real.pi)) ∧
        (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) 1,Related (drawing (f t)) (drawing (f u)) ↔ t=u) := by
  obtain ⟨D,c,d,w⟩ := picture_catalogue.some.marks
  refine ⟨D,c,d,?_⟩
  intro S r
  obtain ⟨p,⟨b,e⟩,_⟩ := (drawing_onto S).mp r
  obtain ⟨q,k,l⟩ := w p b
  refine ⟨p,b,e,q,k,?_⟩
  rcases l with j|⟨f,a,b₀,b₁,g,i⟩
  · exact Or.inl j
  obtain ⟨m,h,_⟩ := constant_winding isPreconnected_Icc (nonempty_Icc.mpr zero_le_one)
    a.continuousOn (fun _ u => prime_canonical (g u).1)
  exact Or.inr ⟨f,m,a,b₀,b₁,fun t u => ⟨g u,h t u⟩,fun _ j _ k =>
    (separate (g j) (g k)).trans ⟨i j k,congrArg f⟩⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
/-- In each chart every choice of its entries gives a solution. -/
theorem parameters {s : Set Signature} (A : Catalogue 4 s) (h : ∀ p∈s,prime p)
    (i : A.Index) (n : ℕ) :
    let P := A.chart i
    (∀ x∈cube P.dim,Canonical (repeatCode (P.param x) (n+1))) ∧
    AnalyticOnNhd ℝ (fun z : Space P.dim × ℝ => route (repeatCode (P.param z.1) (n+1)) z.2)
      (cube P.dim ×ˢ univ) ∧
    (∃ D : Signature → Space P.dim,ContDiff ℝ ω D ∧
      ∀ x∈cube P.dim,D (repeatCode (P.param x) (n+1))=x) ∧
    ∃! m : ℤ,∀ x∈cube P.dim,total (repeatCode (P.param x) (n+1))=m*(2*Real.pi) := by
  have j (x) (hx : x∈cube (A.chart i).dim) : prime ((A.chart i).param x) :=
    h _ (A.inside ⟨i,x,hx⟩)
  exact ⟨fun x hx => repeat_canonical (j x hx) _ (Nat.succ_pos _),
    joint (A.chart i) _,analytic_readout (A.chart i) _,winding_label _ j _⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
/-- Two countable lists of disjoint analytic charts, each with at most
four free real coordinates. The first keeps direction and separates
cover multiplicity. The second classifies unparametrized images. -/
theorem classification_by_families :
    ∃ (A : Catalogue 4 base) (B : Catalogue 4 portraits),
      (∀ p,Canonical p ↔ ∃! r : Directed A,code A r=p) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r : Directed A,Describes (code A r) c) ∧
      (∀ c,Images.Recurs c ↔ ∃! r : Directed A,Describes (code A r) c) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r : A.Input,Traverses (Shooting.cut (A.value r)) c) ∧
      (∀ S,realized S ↔ ∃! r : B.Input,Related (picture (imageKey B r)) S) ∧
      (∀ r : B.Input,realized (picture (imageKey B r))) ∧
      (∀ c,Images.SelfSimilar c ↔ ∃! r : B.Input,LiesIn c (imageKey B r)) := by
  obtain ⟨A⟩ := primitive_catalogue
  obtain ⟨B⟩ := picture_catalogue
  refine ⟨A,B,?_,directed A,recurring A,oriented A,pictures B,every_picture B,intrinsic B⟩
  intro p
  constructor
  · intro h
    obtain ⟨r,rfl⟩ := code_onto A h
    exact ⟨r,rfl,fun _ t => code_injective A t⟩
  · rintro ⟨r,rfl,_⟩;exact code_valid A r

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.segment_inj
#print axioms ClosedSimilarity.Families.cube_stay
#print axioms ClosedSimilarity.Families.join_block
#print axioms ClosedSimilarity.Families.Catalogue.marks
#print axioms ClosedSimilarity.Families.representatives
#print axioms ClosedSimilarity.Families.parameters
#print axioms ClosedSimilarity.Families.classification_by_families
