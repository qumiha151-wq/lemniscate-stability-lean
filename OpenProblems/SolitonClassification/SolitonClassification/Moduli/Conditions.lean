import SolitonClassification.Moduli.Discrete

/-! # Simultaneous restrictions on energy and winding -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

/-- Any further locally testable condition can be imposed, including
simultaneous equalities and weak or strict inequalities. -/
structure Admissible (S : Set Signature) : Prop where
  valid : ∀ p∈S,Canonical p
  mobile : ∀ p∈moving,Decides p (fun q => q∈S ∧ ¬equilibrium q)
  round : ∀ p : Signature,0<p 0 → Decides p (fun q => q∈S ∧ equilibrium q)

theorem directed_tests : Admissible {p | Canonical p} :=
  ⟨fun _ e => e,fun _ => canonical_moving,fun _ => canonical_fixed⟩

theorem primitive_tests : Admissible base :=
  ⟨fun _ e => prime_canonical e,fun _ => prime_moving,fun _ => prime_fixed⟩

theorem image_tests : Admissible portraits :=
  ⟨fun _ e => prime_canonical e.1,fun _ => portraits_moving,fun _ => portraits_fixed⟩

theorem Admissible.restrict (a : Admissible S) {D : Signature → Prop}
    (h : ∀ p,Decides p D) : Admissible {p | p∈S ∧ D p} := by
  refine ⟨fun p e => a.valid p e.1,fun p i => ?_,fun p i => ?_⟩
  · exact ((a.mobile p i).and (h p)).congr fun _ => and_right_comm
  · exact ((a.round p i).and (h p)).congr fun _ => and_right_comm

theorem Admissible.partition (a : Admissible S) (k : ∀ p∈S,p 0≤M) :
    Tiles (Box 4) S := by
  have b : band S M=S := Set.ext fun p => ⟨fun e => e.1,fun e => ⟨e,k _ e⟩⟩
  rw [←b]
  exact tile_band M a.valid a.mobile a.round

theorem Admissible.table (a : Admissible S) : Nonempty (ShellTable S) := by
  refine shell_table (fun _ e => (a.valid _ e).1) fun n => ?_
  have t : Admissible (shell S n) := a.restrict fun _ =>
    (Decides.le contDiff_const (contDiff_apply _ _ _)).and
      (Decides.lt (contDiff_apply _ _ _) contDiff_const)
  exact t.partition (M:=(n:ℝ)+1) (fun _ i => i.2.2.le)

theorem ShellTable.below (A : ShellTable S) (a : Admissible S) (c : ℝ) :
    {i | ∃ p∈A.part i,action p≤c}.Finite := by
  refine (A.finite (c+1)).subset ?_
  rintro i ⟨p,e,h⟩
  exact ⟨p,e,(length_estimate (a.valid _ (A.valid e))).trans (by linarith only [h])⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

theorem total_analytic : ContDiff ℝ ω total := by
  let f := fun z : Signature × ℝ => route z.1 z.2 .k
  have h : ContDiff ℝ ω f := (contDiff_apply _ _ _).comp route_analytic
  exact (analytic_integral h 0).comp (contDiff_id.prodMk (contDiff_apply _ _ _))

def sublevel (S : Set Signature) (c : ℝ) := {p | p∈S ∧ action p≤c}
def fiber (S : Set Signature) (c : ℝ) := {p | p∈S ∧ action p=c}
def turns (S : Set Signature) (m : ℤ) := {p | p∈S ∧ total p=m*(2*Real.pi)}

theorem Admissible.turns (a : Admissible S) (m : ℤ) : Admissible (turns S m) :=
  a.restrict fun _ => Decides.equal total_analytic contDiff_const

theorem Admissible.energy (a : Admissible S) {c : ℝ} (k : ∀ p∈S,action p≤c) :
    Tiles (Box 4) S :=
  a.partition (M:=c+1) fun p i =>
    (length_estimate (a.valid p i)).trans (add_le_add_left (k p i) _)

theorem Admissible.tile_sublevel (a : Admissible S) (c : ℝ) : Tiles (Box 4) (sublevel S c) := by
  have d : Admissible (sublevel S c) :=
    a.restrict fun _ => Decides.le action_analytic contDiff_const
  exact d.energy (c:=c) (fun _ i => i.2)

theorem Admissible.tile_fiber (a : Admissible S) (c : ℝ) : Tiles (Box 4) (fiber S c) := by
  have d : Admissible (fiber S c) :=
    a.restrict fun _ => Decides.equal action_analytic contDiff_const
  exact d.energy (c:=c) (fun _ i => i.2.le)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

def Deforms (S : Set Signature) (p : Signature) :=
  ∃ (g : ℝ → Signature) (m : ℤ),g 0=p ∧ ContDiff ℝ ω g ∧ (∀ t,deriv g t≠0) ∧
    (∀ t,g t∈S ∧ g t∈portraits ∧ realized (drawing (g t)) ∧ total (g t)=m*(2*Real.pi)) ∧
    (∀ s t,Related (drawing (g s)) (drawing (g t)) ↔ s=t) ∧
    ContDiff ℝ ω (fun z : ℝ × ℝ => route (g z.1) z.2)

theorem RegularThrough.deforms (h : RegularThrough S p) (i : S ⊆ portraits) : Deforms S p := by
  obtain ⟨g,a,j,e,m,d⟩ := h
  have b (t) := prime_canonical (i (m t)).1
  obtain ⟨n,k,_⟩ := constant_winding isPreconnected_univ univ_nonempty
    a.continuous.continuousOn (fun t _ => b t)
  exact ⟨g,n,e,a,d,fun t => ⟨m t,i (m t),image_real (b t),k t (mem_univ _)⟩,
    fun s t => (Families.separate (i (m s)) (i (m t))).trans j.eq_iff,
    route_analytic.comp ((a.comp contDiff_fst).prodMk contDiff_snd)⟩

theorem Tiles.exceptions (a : Tiles (Box 4) S) (i : S ⊆ portraits) :
    {p | p∈S ∧ ¬Deforms S p}.Finite :=
  a.regular_exceptions.subset fun _ e => ⟨e.1,fun k => e.2 (k.deforms i)⟩

/-- The entire deformation can be required to preserve the specified
energy, with the same signed turning and without repeating an image. -/
theorem deformations_at_energy (c : ℝ) :
    {p | p∈fiber portraits c ∧ ¬Deforms (fiber portraits c) p}.Finite :=
  (image_tests.tile_fiber c).exceptions (fun _ i => i.1)

theorem deformations_below_energy (c : ℝ) :
    {p | p∈sublevel portraits c ∧ ¬Deforms (sublevel portraits c) p}.Finite :=
  (image_tests.tile_sublevel c).exceptions (fun _ i => i.1)

theorem deformations_below_length (c : ℝ) :
    {p | p∈band portraits c ∧ ¬Deforms (band portraits c) p}.Finite :=
  (finite_classification c).2.2.exceptions (fun _ i => i.1)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Admissible.partition
#print axioms ClosedSimilarity.Preparation.Admissible.table
#print axioms ClosedSimilarity.Preparation.ShellTable.below
#print axioms ClosedSimilarity.Preparation.total_analytic
#print axioms ClosedSimilarity.Preparation.Admissible.turns
#print axioms ClosedSimilarity.Preparation.Admissible.tile_sublevel
#print axioms ClosedSimilarity.Preparation.Admissible.tile_fiber
#print axioms ClosedSimilarity.Preparation.Tiles.exceptions
#print axioms ClosedSimilarity.Preparation.deformations_at_energy
#print axioms ClosedSimilarity.Preparation.deformations_below_energy
#print axioms ClosedSimilarity.Preparation.deformations_below_length
