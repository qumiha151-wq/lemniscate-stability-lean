import SolitonClassification.Moduli.Conditions

/-! # Coordinates, intrinsic energy and continuous observables -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families (cube)

/-- The inverse can be extended analytically near each point of the
chart. The free parameters run through the full open unit cube. -/
structure ShellChart (B : Set Signature) where
  dim : ℕ
  bound : dim ≤ 4
  param : Space dim → Signature
  decode : Signature → Space dim
  analytic : AnalyticOnNhd ℝ param (cube dim)
  inverse : LocalMap decode B
  image : param '' cube dim=B
  recover : ∀ x∈cube dim,decode (param x)=x

theorem Box.chart {B : Set Signature} (h : Box 4 B) : Nonempty (ShellChart B) := by
  obtain ⟨d,r,u,v,a,b,e,k⟩ := h
  exact ⟨⟨d,r,u,v,a.opened (cube_open d),b,e,k⟩⟩

namespace ShellTable

variable {S : Set Signature} (A : ShellTable S)

def chart (i : A.Index) : ShellChart (A.part i) :=
  Classical.choice (A.piece i).chart

def Input := Σ i : A.Index,{x : Space (A.chart i).dim // x∈cube (A.chart i).dim}

def value (r : A.Input) : Signature := (A.chart r.1).param r.2.1

theorem part_value (r : A.Input) : A.value r∈A.part r.1 :=
  (A.chart r.1).image.le ⟨_,r.2.2,rfl⟩

theorem inside_value (r : A.Input) : A.value r∈S :=
  A.valid (A.part_value r)

theorem decode_value (r : A.Input) :
    (A.chart r.1).decode (A.value r)=r.2.1 :=
  (A.chart r.1).recover _ r.2.2

theorem injective : Function.Injective A.value := by
  rintro ⟨i,x,h⟩ ⟨j,y,k⟩ e
  change (A.chart i).param x=(A.chart j).param y at e
  have q := A.unique ((A.chart i).image.le ⟨x,h,e⟩)
    ((A.chart j).image.le ⟨y,k,rfl⟩)
  subst j
  have u : x=y :=
    ((A.chart i).recover x h).symm.trans
      ((congrArg (A.chart i).decode e).trans ((A.chart i).recover y k))
  subst y
  rfl

theorem complete (p : Signature) (h : p∈S) : ∃! r,A.value r=p := by
  obtain ⟨i,w,_⟩ := (A.onto p).mp h
  obtain ⟨x,k,e⟩ := (A.chart i).image.ge w
  exact ⟨⟨i,x,k⟩,e,fun _ l => A.injective (l.trans e.symm)⟩

theorem membership (p : Signature) : p∈S ↔ ∃! r,A.value r=p := by
  refine ⟨A.complete p,?_⟩
  rintro ⟨r,rfl,_⟩
  exact A.inside_value r

theorem joint (i : A.Index) :
    AnalyticOnNhd ℝ (fun z : Space (A.chart i).dim × ℝ =>
      route ((A.chart i).param z.1) z.2) (cube (A.chart i).dim ×ˢ univ) :=
  Families.trajectory (A.chart i).analytic

theorem winding (valid : ∀ p∈S,Canonical p) (i : A.Index) :
    ∃! m : ℤ,∀ x∈cube (A.chart i).dim,
      Families.total ((A.chart i).param x)=m*(2*Real.pi) :=
  Families.constant_winding (Families.connected_cube _)
    ⟨fun _ => 1/2,fun _ => ⟨by norm_num,by norm_num⟩⟩
    (A.chart i).analytic.continuousOn
    (fun x j => valid _ (A.inside_value ⟨i,x,j⟩))

end ShellTable

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

def bendingAction (c : ClosedUnitFrenetCurve) := c.period * ∫ t in (0:ℝ)..c.period,c.k t^2

/-- Scale and the chosen initial point disappear from the observable. -/
theorem action_intrinsic {c : ClosedUnitFrenetCurve} (h : p∈returns) (e : Describes p c) :
    action p=bendingAction c := by
  obtain ⟨m,a,rfl⟩ := realizes h.1 h.2
  obtain ⟨s,d,b,l,r⟩ := e
  rw [from_anchor a] at r
  change ∀ t,c.k t=m.curve.k (s+t/d)/d at r
  have per : Function.Periodic (fun t => m.curve.k t^2) m.curve.period := by
    intro u; simp only [m.curve.periodic_k u]
  rw [action,from_anchor a,bendingAction,l]
  change m.curve.period*(∫ t in (0:ℝ)..m.curve.period,m.curve.k t^2) =
    d*m.curve.period*(∫ t in (0:ℝ)..d*m.curve.period,c.k t^2)
  simp only [r,div_pow]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun t => m.curve.k (s+t)^2) b.ne',
    zero_div,mul_div_cancel_left₀ _ b.ne',smul_eq_mul,
    intervalIntegral.integral_comp_add_left (fun t => m.curve.k t^2),add_zero,
    per.intervalIntegral_add_eq s 0,zero_add]
  field_simp

def energies (B : ℝ) := {x : ℝ | x≤B ∧ ∃ c,Images.SelfSimilar c ∧ bendingAction c=x}

theorem energies_eq (B : ℝ) :
    energies B=action '' sublevel {p | Canonical p} B := by
  ext x
  constructor
  · rintro ⟨k,c,j,rfl⟩
    obtain ⟨p,⟨a,b⟩,_⟩ := (all_shapes c).mp j
    have w := action_intrinsic ⟨a.1,a.2.1⟩ b
    exact ⟨p,⟨a,w.le.trans k⟩,w⟩
  · rintro ⟨p,⟨a,b⟩,rfl⟩
    obtain ⟨c,_,_,j,d⟩ := produces a
    exact ⟨b,c,j,(action_intrinsic ⟨a.1,a.2.1⟩ d).symm⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {n : ℕ} {f : E → ℝ}

namespace Tiles

/-- A real continuous observable on a finite family takes values in a
finite union of intervals. Singletons and missing endpoints are allowed. -/
theorem spectrum (b : Tiles (Box n) S) (c : Continuous f) :
    ∃ D : Set (Set ℝ),D.Finite ∧ (∀ I∈D,Set.OrdConnected I) ∧ f '' S=⋃₀ D := by
  obtain ⟨ι,q,B,h,m,_⟩ := b
  let _ := q
  refine ⟨_,finite_range (fun i => f '' B i),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ((h i).connected.image f c.continuousOn).ordConnected
  · ext z
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨i,t⟩ := (m x).mp k
      exact mem_sUnion.mpr ⟨_,⟨i,rfl⟩,x,t,rfl⟩
    · intro k
      obtain ⟨_,⟨i,rfl⟩,x,t,rfl⟩ := mem_sUnion.mp k
      exact ⟨x,(m x).mpr ⟨i,t⟩,rfl⟩

theorem spectrum_finite (b : Tiles (Box n) S) (c : Continuous f)
    (k : (f '' S).Countable) : (f '' S).Finite := by
  obtain ⟨D,d,a,e⟩ := b.spectrum c
  rw [e] at k ⊢
  exact d.sUnion fun I h =>
    (Families.countable_singleton (k.mono (subset_sUnion_of_mem h))
      (a I h).isPreconnected).finite

theorem spectrum_interval (b : Tiles (Box n) S) (c : Continuous f)
    (k : (f '' S).Infinite) : ∃ a b : ℝ,a<b ∧ Ioo a b ⊆ f '' S := by
  obtain ⟨D,d,w,e⟩ := b.spectrum c
  rw [e] at k ⊢
  have u : ∃ I∈D,I.Infinite := by
    by_contra h
    exact k (d.sUnion (fun I j => by_contra fun p => h ⟨I,j,p⟩))
  obtain ⟨I,i,r⟩ := u
  have s : I ⊆ ⋃₀ D := subset_sUnion_of_mem i
  obtain ⟨x,j,y,l,z⟩ := r.nontrivial
  rcases z.lt_or_gt with v|v
  · exact ⟨x,y,v,Ioo_subset_Icc_self.trans (((w I i).out j l).trans s)⟩
  · exact ⟨y,x,v,Ioo_subset_Icc_self.trans (((w I i).out l j).trans s)⟩

end Tiles

/-- Criticality tested along two-sided analytic arcs in the constraint
set. This definition also applies at singular points and on its boundary. -/
def arcCritical (f : E → ℝ) (S : Set E) :=
  {p | p∈S ∧ ∀ (g : ℝ → E) (t : ℝ),g t=p → AnalyticAt ℝ g t →
    (∀ᶠ r in 𝓝 t,g r∈S) → deriv (f ∘ g) t=0}

theorem extrema_critical :
    {p | p∈S ∧ IsLocalExtrOn f S p} ⊆ arcCritical f S := by
  rintro p ⟨i,h⟩
  refine ⟨i,?_⟩
  rintro g t rfl k w
  have v : Tendsto g (𝓝 t) (𝓝[S] (g t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨k.continuousAt,w⟩
  have l : IsLocalExtr (f ∘ g) t := IsExtrFilter.comp_tendsto h v
  exact l.deriv_eq_zero

theorem Box.critical_value {A : Set E} (a : AnalyticOnNhd ℝ f S)
    (b : Box n A) (d : A ⊆ arcCritical f S) (x y : E) (h : x∈A) (k : y∈A) :
    f x=f y := by
  rcases b.join x y h k with rfl|⟨g,c,rfl,rfl,m,_⟩
  · rfl
  have q : MapsTo g (Icc (0:ℝ) 1) S := fun _ i => (d (m i)).1
  have an : AnalyticOnNhd ℝ (f ∘ g) (Icc (0:ℝ) 1) :=
    fun t j => (a _ (q j)).comp (c t j)
  obtain ⟨t,j,l⟩ := exists_deriv_eq_slope (f ∘ g) (show (0:ℝ)<1 by norm_num)
    an.continuousOn
    (fun _ w => (an _ (Ioo_subset_Icc_self w)).differentiableAt.differentiableWithinAt)
  have i := Ioo_subset_Icc_self j
  have e := (d (m i)).2 g t rfl (c _ i)
    (Filter.mem_of_superset (Icc_mem_nhds j.1 j.2) q)
  rw [e,sub_zero,div_one] at l
  exact (sub_eq_zero.mp l.symm).symm

theorem Tiles.critical_values (b : Tiles (Box n) (arcCritical f S))
    (a : AnalyticOnNhd ℝ f S) : (f '' arcCritical f S).Finite := by
  obtain ⟨ι,c,B,h,m,_⟩ := b
  let _ := c
  have w (i : ι) : ∃ p,p∈B i := (h i).nonempty
  choose u r using w
  apply (finite_range (fun i => f (u i))).subset
  rintro _ ⟨x,j,rfl⟩
  obtain ⟨i,k⟩ := (m _).mp j
  exact ⟨i,(h i).critical_value a (fun y e => (m y).mpr ⟨i,e⟩) _ _ (r i) k⟩

/-- Finiteness of constrained local extremum values when the critical
set has finite analytic tests near every point of its closure. -/
theorem finite_extremum_values {A : Set (Space n)} {g : Space n → ℝ}
    (h : Bornology.IsBounded A) (a : AnalyticOnNhd ℝ g A)
    (w : ∀ o∈closure (arcCritical g A),Decides o (·∈arcCritical g A)) :
    (g '' {p | p∈A ∧ IsLocalExtrOn g A p}).Finite := by
  have b : Bornology.IsBounded (arcCritical g A) := h.subset (fun _ j => j.1)
  exact ((partition_closure b w).critical_values a).subset (image_mono extrema_critical)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Box.chart
#print axioms ClosedSimilarity.Preparation.ShellTable.inside_value
#print axioms ClosedSimilarity.Preparation.ShellTable.decode_value
#print axioms ClosedSimilarity.Preparation.ShellTable.injective
#print axioms ClosedSimilarity.Preparation.ShellTable.complete
#print axioms ClosedSimilarity.Preparation.ShellTable.membership
#print axioms ClosedSimilarity.Preparation.ShellTable.joint
#print axioms ClosedSimilarity.Preparation.ShellTable.winding
#print axioms ClosedSimilarity.Preparation.action_intrinsic
#print axioms ClosedSimilarity.Preparation.energies_eq
#print axioms ClosedSimilarity.Preparation.Tiles.spectrum
#print axioms ClosedSimilarity.Preparation.Tiles.spectrum_finite
#print axioms ClosedSimilarity.Preparation.Tiles.spectrum_interval
#print axioms ClosedSimilarity.Preparation.extrema_critical
#print axioms ClosedSimilarity.Preparation.Box.critical_value
#print axioms ClosedSimilarity.Preparation.Tiles.critical_values
#print axioms ClosedSimilarity.Preparation.finite_extremum_values
