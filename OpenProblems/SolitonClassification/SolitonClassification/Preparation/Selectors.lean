import SolitonClassification.Preparation.Projection

/-! # Canonical points, least periods and image representatives -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature}

/-- Read a lexicographic inequality by excluding every possible
first coordinate at which the reverse strict inequality holds. -/
theorem decide_quad_le {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {x y : U → Quad} (o : U) (a : ContDiff ℝ ω x) (b : ContDiff ℝ ω y) :
    Decides o (fun z => toLex (x z) ≤ toLex (y z)) := by
  let D (i : Fin 4) (z : U) := (∀ j < i,y z j=x z j) ∧ y z i<x z i
  have d (i : Fin 4) : Decides o (D i) :=
    (Decides.all (D:=fun j z => y z j=x z j) (finite_Iio i)
      (fun j _ => Decides.equal (contDiff_pi.mp b j) (contDiff_pi.mp a j))).and
        (Decides.lt (contDiff_pi.mp b i) (contDiff_pi.mp a i))
  have g : Decides o (fun z => ∀ i∈(univ : Set (Fin 4)),¬D i z) :=
    Decides.all (D:=fun i z => ¬D i z) finite_univ (fun i _ => (d i).neg)
  refine g.congr ?_
  intro z
  rw [← not_lt]
  change (∀ i∈(univ : Set (Fin 4)),¬D i z) ↔ ¬∃ i : Fin 4,D i z
  exact ⟨fun h ⟨i,k⟩ => h i (mem_univ i) k,fun h i _ k => h ⟨i,k⟩⟩

theorem decide_overtakes (i : Direction) (z : Signature × ℝ) :
    Decides z (fun w => overtakes i w.1 w.2) :=
  decide_quad_le z (cut_smooth.comp contDiff_fst) (score_smooth i)

theorem normalized_smooth : ContDiff ℝ ω Families.normalized := by
  unfold Families.normalized
  fun_prop

theorem decide_winner (z : Signature × ℝ) : Decides z (·∈winner) := by
  have d : Decides (Families.normalized z) (fun w : Signature × ℝ => selected w.1 w.2) := by
    unfold selected
    refine Decides.and (Decides.le (contDiff_pi.mp route_analytic .k) (by fun_prop)) ?_
    refine Decides.imp (Decides.equal (contDiff_pi.mp route_analytic .k) (by fun_prop)) ?_
    refine Decides.and (Decides.le tangent_an (by fun_prop)) ?_
    exact Decides.imp (Decides.equal tangent_an (by fun_prop))
      (Decides.le normal_an (by fun_prop))
  exact d.precomp (f:=Families.normalized) normalized_smooth

theorem residual_smooth : ContDiff ℝ ω residualSq :=
  contDiff_iff_contDiffAt.mpr fun x => (residual_analytic x (mem_univ _)).contDiffAt

theorem decide_returns (p : Signature) : Decides p (·∈returns) :=
  (Decides.lt (f:=fun _ : Signature => 0) contDiff_const (contDiff_apply ℝ ℝ 0)).and
    (Decides.equation residual_smooth)

theorem decide_equilibrium (p : Signature) : Decides p equilibrium := by
  unfold equilibrium
  refine Decides.and (Decides.equal (by fun_prop) (by fun_prop)) ?_
  exact Decides.and (Decides.equal (by fun_prop) (by fun_prop))
    (Decides.equal (by fun_prop) (by fun_prop))

theorem decide_comparisons (h : p∈moving) :
    Decides p (fun q => ∀ t∈Icc (0:ℝ) 1,critical (q,t)=0 → (q,t)∈winner) := by
  have j := decide_hit (a:=0) (b:=1) (D:=fun z => z∉winner)
    critical_an (nonflat _ h) (fun _ _ => (decide_winner _).neg)
  refine j.neg.congr ?_
  intro q
  constructor
  · intro m t u e
    by_contra w
    exact m ⟨t,u,e,w⟩
  · rintro m ⟨t,u,e,w⟩
    exact w (m t u e)

/-- On the noncircular part, compare all stationary points,
including ties at multiple roots. -/
theorem canonical_moving (h : p∈moving) :
    Decides p (fun q => Canonical q ∧ ¬equilibrium q) := by
  refine (((decide_returns p).and (decide_equilibrium p).neg).and
    (decide_comparisons h)).congr ?_
  intro q
  constructor
  · rintro ⟨⟨⟨l,r⟩,m⟩,j⟩
    exact ⟨⟨l,r,fun e => (m e).elim,fun _ => (scaled_compare l).mp j⟩,m⟩
  · rintro ⟨c,m⟩
    exact ⟨⟨⟨c.1,c.2.1⟩,m⟩,(scaled_compare c.1).mpr (c.2.2.2 m)⟩

theorem canonical_fixed (_h : 0<p 0) :
    Decides p (fun q => Canonical q ∧ equilibrium q) := by
  have b : Decides p (fun q => q 1=0) := Decides.equation (contDiff_apply ℝ ℝ 1)
  refine ((decide_returns p).and ((decide_equilibrium p).and b)).congr ?_
  intro q
  constructor
  · rintro ⟨⟨l,r⟩,e,z⟩
    exact ⟨⟨l,r,fun _ => z,fun m => (m e).elim⟩,e⟩
  · rintro ⟨c,e⟩
    exact ⟨⟨c.1,c.2.1⟩,e,c.2.2.1 e⟩

/-- A formal return at every trial period would give positive
periods arbitrarily close to zero, contrary to unit speed. -/
theorem probe_nonflat (h : 0<p 0) :
    ¬∀ t : ℝ,(residualSq ∘ probe) (p,t)=0 := by
  intro w
  obtain ⟨r,a,b⟩ := positive_gap p
  have m : p 0*((r/2)/p 0)=r/2 := mul_div_cancel₀ _ h.ne'
  have y : residualSq (resize p (r/2))=0 := by
    rw [← m]
    exact w ((r/2)/p 0)
  have z := (periodic_iff _).mp y
  rw [resize_pos,same_route (resize_cut p (r/2))] at z
  have k := b (r/2) ⟨half_pos a,z⟩
  linarith only [a,k]

theorem decide_middle (h : 0<p 0) :
    Decides p (Clear (residualSq ∘ probe) (1/3) (2/3) 0) := by
  have d (z : Signature × ℝ) : Decides z (fun _ => (0:ℝ)=0) :=
    Decides.equation (f:=fun _ : Signature × ℝ => 0) contDiff_const
  have j := decide_hit (a:=1/3) (b:=2/3) (D:=fun _ => (0:ℝ)=0)
    (residual_smooth.comp probe_smooth) (probe_nonflat h) (fun _ _ => d _)
  refine j.neg.congr ?_
  intro q
  exact ⟨fun m t u z => m ⟨t,u,z,rfl⟩,fun m ⟨t,u,z,_⟩ => m t u z⟩

theorem primitive_on {D : Signature → Prop} (h : 0<p 0)
    (c : Decides p (fun q => Canonical q ∧ D q)) :
    Decides p (fun q => prime q ∧ D q) := by
  refine (c.and (decide_middle h)).congr ?_
  intro q
  rw [primitive_test q]
  exact ⟨fun ⟨⟨k,m⟩,w⟩ => ⟨⟨k,w⟩,m⟩,fun ⟨⟨k,w⟩,m⟩ => ⟨⟨k,m⟩,w⟩⟩

theorem prime_moving (h : p∈moving) :
    Decides p (fun q => prime q ∧ ¬equilibrium q) :=
  primitive_on h.1.1 (canonical_moving h)

theorem prime_fixed (h : 0<p 0) :
    Decides p (fun q => prime q ∧ equilibrium q) :=
  primitive_on h (canonical_fixed h)

theorem compare_direction (i : Direction) (h : p∈moving) :
    Decides p (fun q => ∃ t∈Icc (0:ℝ) 1,
      critical (q,t)=0 ∧ overtakes i q (t*q 0)) := by
  refine decide_hit (D:=fun w => overtakes i w.1 (w.2*w.1 0))
    critical_an (nonflat p h) ?_
  intro t _
  exact (decide_overtakes i (Families.normalized (p,t))).precomp (f:=Families.normalized) normalized_smooth

theorem compare_fixed (i : Direction) (p : Signature) :
    Decides p (fun q => overtakes i q 0) :=
  (decide_overtakes i (p,0)).precomp (f:=fun q : Signature => (q,0))
    (contDiff_id.prodMk contDiff_const)

theorem portraits_on {D : Signature → Prop} {H : Direction → Signature → Prop}
    (a : Decides p (fun q => prime q ∧ D q)) (k : ∀ i,Decides p (H i))
    (e : ∀ q,Canonical q → D q → ∀ i,H i q ↔ matchSign i q) :
    Decides p (fun q => q∈portraits ∧ D q) := by
  have u : Decides p (fun q => ∀ i∈(univ : Set Direction),H i q) :=
    Decides.all (D:=H) finite_univ (fun i _ => k i)
  refine (a.and u).congr ?_
  intro q
  have l (b : prime q) : ImageDomain (Shooting.cut q) ↔ ∀ i,matchSign i q := by
    have c := prime_canonical b
    rw [ImageDomain,← minimum_iff c,minimum_test c]
  constructor
  · rintro ⟨⟨b,d⟩,v⟩
    exact ⟨⟨b,(l b).mpr fun i => (e q (prime_canonical b) d i).mp
      (v i (mem_univ i))⟩,d⟩
  · rintro ⟨⟨b,r⟩,d⟩
    exact ⟨⟨b,d⟩,fun i _ => (e q (prime_canonical b) d i).mpr ((l b).mp r i)⟩

theorem portraits_moving (h : p∈moving) :
    Decides p (fun q => q∈portraits ∧ ¬equilibrium q) := by
  refine portraits_on (H:=fun i q => ∃ t∈Icc (0:ℝ) 1,
    critical (q,t)=0 ∧ overtakes i q (t*q 0))
    (prime_moving h) (fun i => compare_direction i h) ?_
  intro q c m i
  rw [match_moving i (show q∈moving from ⟨⟨c.1,c.2.1⟩,m⟩)]
  exact ⟨fun ⟨t,j,z,u⟩ => ⟨t,⟨j,u⟩,z⟩,fun ⟨t,⟨j,u⟩,z⟩ => ⟨t,j,z,u⟩⟩

theorem portraits_fixed (h : 0<p 0) :
    Decides p (fun q => q∈portraits ∧ equilibrium q) :=
  portraits_on (H:=fun i q => overtakes i q 0)
    (prime_fixed h) (fun i => compare_fixed i p)
    (fun _ c k i => (match_fixed i c k).symm)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.canonical_moving
#print axioms ClosedSimilarity.Preparation.canonical_fixed
#print axioms ClosedSimilarity.Preparation.probe_nonflat
#print axioms ClosedSimilarity.Preparation.prime_moving
#print axioms ClosedSimilarity.Preparation.prime_fixed
#print axioms ClosedSimilarity.Preparation.portraits_moving
#print axioms ClosedSimilarity.Preparation.portraits_fixed
