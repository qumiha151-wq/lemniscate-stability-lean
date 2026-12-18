import SolitonClassification.Moduli.Conditions

/-! # Components and analytic cells after discarding the period coordinate

Projection alone preserves finite connected covers. To retain analytic
cells with analytic inverse coordinates we restrict the existential
period variable to an interval of roots of a nonflat analytic function.
The least period need not be assumed continuous across different cells. -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology ComplexConjugate
namespace ClosedSimilarity.Extensions

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.ShapeMoments.Images
open ClosedSimilarity.Preparation ClosedSimilarity.Families
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {S : Set Signature} {M : ℝ}

theorem outside {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → Prop} {x : E} (k : x ∉ closure {y | D y}) : Decides x D := by
  have n : ∀ᶠ y in 𝓝 x, ¬ D y := not_frequently.mp (mt mem_closure_iff_frequently.mpr k)
  refine ⟨∅,finite_empty,by simp,?_⟩
  filter_upwards [n,eventually_eventually_nhds.mpr n] with y a b L l _
  exact (b.filter_mono l).mono fun _ t => iff_of_false a t

/-- The moving and round tests need only hold at their own limit points. -/
theorem bounded_test (a : Preparation.Admissible S) (m : ∀ p∈S,p 0≤M) (p : Signature) :
    Decides p (·∈S) := by
  have v (q : Signature) (h : q∈S) := And.intro (a.valid q h) (m q h)
  have b : Decides p (fun q => q∈S ∧ ¬equilibrium q) := by
    by_cases h : p ∈ closure {q | q∈S ∧ ¬equilibrium q}
    · exact a.mobile p (moving_limit h (fun q i => v q i.1) (fun _ i => i.2))
    · exact outside h
  have c : Decides p (fun q => q∈S ∧ equilibrium q) := by
    by_cases h : p ∈ closure {q | q∈S ∧ equilibrium q}
    · exact a.round p (band_limit (M:=M) (closure_mono (fun q i => v q i.1) h)).1
    · exact outside h
  exact (b.or c).congr fun q => by tauto

def addPeriod (z : Quad × ℝ) := Shooting.attach z.1 z.2

theorem attach_analytic : ContDiff ℝ ω addPeriod := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [addPeriod,Shooting.attach] <;> fun_prop

theorem period_nonflat (q : Quad) : ¬∀ t,(residualSq ∘ addPeriod) (q,t)=0 := by
  intro all
  apply probe_nonflat (p:=Shooting.attach q 1) (by change (0:ℝ)<1; norm_num)
  intro t
  change residualSq (Shooting.attach (Shooting.cut (Shooting.attach q 1)) (1*t))=0
  rw [cut_attach,one_mul]
  exact all t

theorem four_test (a : Preparation.Admissible S) (m : ∀ p∈S,p 0≤M) (q : Quad) :
    Decides q (·∈Shooting.cut '' S) := by
  have j := decide_hit (a:=0) (b:=M) (D:=fun z => addPeriod z∈S)
    (residual_smooth.comp attach_analytic) (period_nonflat q)
    (fun t _ => (bounded_test a m (addPeriod (q,t))).precomp attach_analytic)
  refine j.congr fun y => ?_
  constructor
  · rintro ⟨t,_,_,u⟩
    exact ⟨_,u,cut_attach _ _⟩
  · rintro ⟨p,h,rfl⟩
    refine ⟨p 0,⟨(a.valid p h).1.le,m _ h⟩,?_⟩
    change residualSq (Shooting.attach (Shooting.cut p) (p 0))=0 ∧
      Shooting.attach (Shooting.cut p) (p 0)∈S
    rw [attach_cut]
    exact ⟨(a.valid p h).2.1,h⟩

theorem four_cells (a : Preparation.Admissible S) (m : ∀ p∈S,p 0≤M) :
    Tiles (Box 4) (Shooting.cut '' S) := by
  have b := (band_bounded M).subset (show S ⊆ {p | Canonical p ∧ p 0≤M} from
    fun _ h => ⟨a.valid _ h,m _ h⟩)
  have r := b.isCompact_closure.image cut_smooth.continuous
  exact partition_closure (r.isBounded.subset (image_mono subset_closure))
    (fun q _ => four_test a m q)

section Components
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {A : Set E}

theorem box_path (b : Box n A) : IsPathConnected A := by
  obtain ⟨d,_,u,_,a,_,e,_⟩ := b
  have cv : Convex ℝ (cube d) := by
    have f : cube d=univ.pi (fun _ : Fin d => Ioo (0:ℝ) 1) := by
      ext x; simp [cube,Set.mem_pi]
    rw [f]
    exact convex_pi fun _ _ => convex_Ioo _ _
  rw [←e]
  exact (cv.isPathConnected ⟨fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩⟩).image' a.cont

/-- Both ordinary connected components and path components are counted
as subsets of the original parameter space, including in the empty case. -/
def FiniteCells (n : ℕ) (A : Set E) :=
  Tiles (Box n) A ∧ (connectedComponentIn A '' A).Finite ∧ (pathComponentIn A '' A).Finite

theorem count_cells (h : Tiles (Box n) A) : FiniteCells n A := by
  refine ⟨h,?_⟩
  obtain ⟨ι,c,a,b,k,_⟩ := h
  have pick : ∀ i,∃ q,q∈a i := fun i => (b i).nonempty
  choose q u using pick
  have sub (i : ι) : a i ⊆ A := fun _ e => (k _).mpr ⟨i,e⟩
  constructor
  · apply (finite_range fun i => connectedComponentIn A (q i)).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,e⟩ := (k x).mp hx
    exact ⟨i,connectedComponentIn_eq ((b i).connected.subset_connectedComponentIn
      (u i) (sub i) e)⟩
  · apply (finite_range fun i => pathComponentIn A (q i)).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,e⟩ := (k x).mp hx
    have j := ((box_path (b i)).joinedIn _ (u i) x e).mono (sub i)
    refine ⟨i,Set.ext fun y => ?_⟩
    exact ⟨fun f => j.symm.trans f,fun f => j.trans f⟩

end Components

/-- Domain of oriented four-number codes, written without a minimum
operator. There must be some legal length not exceeding the bound. -/
def orientedBand (M : ℝ) := {q : Quad | ∃ l, l≤M ∧ Canonical (Shooting.attach q l)}

def imageBand (M : ℝ) := {q : Quad | q∈orientedBand M ∧ ImageDomain q}

theorem oriented_eq (M : ℝ) : orientedBand M=Shooting.cut '' band base M := by
  ext q
  constructor
  · rintro ⟨l,h,e⟩
    obtain ⟨r,d,_⟩ := shortest (q:=q) ⟨l,e⟩
    refine ⟨Shooting.attach q r,⟨?_,(d.2 e).trans h⟩,cut_attach _ _⟩
    change Primitive (Shooting.cut (Shooting.attach q r)) r
    rw [cut_attach]
    exact d
  · rintro ⟨p,⟨a,b⟩,rfl⟩
    exact ⟨p 0,b,(show prime p from a).1⟩

theorem image_eq (M : ℝ) : imageBand M=Shooting.cut '' band portraits M := by
  ext q
  change (q∈orientedBand M ∧ ImageDomain q) ↔ _
  rw [oriented_eq]
  constructor
  · rintro ⟨⟨p,⟨a,b⟩,rfl⟩,k⟩
    exact ⟨p,⟨⟨a,k⟩,b⟩,rfl⟩
  · rintro ⟨p,⟨⟨a,k⟩,b⟩,rfl⟩
    exact ⟨⟨p,⟨a,b⟩,rfl⟩,k⟩

theorem band_four (a : Preparation.Admissible S) (M : ℝ) :
    FiniteCells 4 (Shooting.cut '' band S M) := by
  have d : Preparation.Admissible (band S M) :=
    a.restrict fun _ => Decides.le (contDiff_apply _ _ _) contDiff_const
  exact count_cells (four_cells d (M:=M) fun _ i => i.2)

/-- No fixed bound on the number of traversals, no sign condition on
curvature, and no rotation cutoff. -/
theorem length_domains (M : ℝ) :
    FiniteCells 4 (band {p | Canonical p} M) ∧
    FiniteCells 4 (orientedBand M) ∧ FiniteCells 4 (imageBand M) := by
  rw [oriented_eq,image_eq]
  exact ⟨count_cells (finite_classification M).1,band_four primitive_tests M,
    band_four image_tests M⟩

theorem energy_four (a : Preparation.Admissible S) (c : ℝ) :
    FiniteCells 4 (Shooting.cut '' sublevel S c) := by
  have d : Preparation.Admissible (sublevel S c) :=
    a.restrict fun _ => Decides.le action_analytic contDiff_const
  exact count_cells (four_cells d (M:=c+1) fun p i =>
    (length_estimate (a.valid p i.1)).trans (add_le_add_left i.2 _))

theorem energy_domains (c : ℝ) :
    FiniteCells 4 (sublevel {p | Canonical p} c) ∧
    FiniteCells 4 (Shooting.cut '' sublevel base c) ∧
    FiniteCells 4 (Shooting.cut '' sublevel portraits c) :=
  ⟨count_cells (directed_tests.tile_sublevel c),energy_four primitive_tests c,
    energy_four image_tests c⟩

theorem energy_turn_domains (c : ℝ) (m : ℤ) :
    FiniteCells 4 (sublevel (turns {p | Canonical p} m) c) ∧
    FiniteCells 4 (Shooting.cut '' sublevel (turns base m) c) ∧
    FiniteCells 4 (Shooting.cut '' sublevel (turns portraits m) c) :=
  ⟨count_cells ((directed_tests.turns m).tile_sublevel c),
    energy_four (primitive_tests.turns m) c,energy_four (image_tests.turns m) c⟩

end ClosedSimilarity.Extensions

#print axioms ClosedSimilarity.Extensions.four_test
#print axioms ClosedSimilarity.Extensions.four_cells
#print axioms ClosedSimilarity.Extensions.count_cells
#print axioms ClosedSimilarity.Extensions.oriented_eq
#print axioms ClosedSimilarity.Extensions.image_eq
#print axioms ClosedSimilarity.Extensions.length_domains
#print axioms ClosedSimilarity.Extensions.energy_domains
#print axioms ClosedSimilarity.Extensions.energy_turn_domains
