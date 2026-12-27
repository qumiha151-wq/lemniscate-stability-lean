import SolitonClassification.PitchSet.IncidentStrips

/-! # Incident cells for the finite analytic tests of the shooting data -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {o : E} {f : ℝ → E} {r s : E → ℝ}
    {P : E → Polynomial ℝ} {m n : ℕ} {a b : ℝ}

def AtOrigin (n : ℕ) (o : E) :=
  ∀ B : E → Filter E → Prop,After o B → ∀ U∈𝓝 o,
    ∃ V∈𝓝 o,V ⊆ U ∧ Tiles (fun A => Box n A ∧ Reaches o A ∧ ∀ x∈A,B x (𝓝[A] x)) V

theorem narrow {p : Polynomial ℝ} (h : p≠0) {V : Set ℝ} (v : V∈𝓝 (0:ℝ)) :
    ∃ r : ℝ,0<r ∧ Ioo (-r) r⊆V ∧ ∀ t∈Icc (-r) r,p.eval t=0 → t=0 := by
  have d : ({x | p.IsRoot x} \ {0})ᶜ ∈ 𝓝 (0:ℝ) :=
    ((finite_setOfPred_isRoot h).sdiff (t:={0})).isClosed.isOpen_compl.mem_nhds
      (fun j => j.2 rfl)
  obtain ⟨r,u,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem v d)
  rw [Real.closedBall_eq_Icc,zero_add,zero_sub] at k
  exact ⟨r,u,Ioo_subset_Icc_self.trans (k.trans inter_subset_left),fun _ i j =>
    by_contra fun l => (k i).2 ⟨j,l⟩⟩

theorem center_cylinder [FiniteDimensional ℝ E] {S : Finset (E → Polynomial ℝ)}
    (h : AtOrigin n (0:E)) (p : ∀ q∈S,Family 0 q ∧ ∀ y,q y≠0)
    {U : Set (E × ℝ)} (g : U∈𝓝 0) :
    ∃ V∈𝓝 (0:E × ℝ),V ⊆ U ∧
      Tiles (fun A => Box (n+1) A ∧ Reaches 0 A ∧ Labelled S A) V := by
  let P (x : E) := ∏ q∈S,q x
  have c : Family 0 P := family_prod fun q i => (p q i).1
  have d : P 0≠0 := Finset.prod_ne_zero_iff.mpr fun q i => (p q i).2 _
  obtain ⟨K,k,J,j,o⟩ := mem_nhds_prod_iff.mp g
  obtain ⟨r,u,y,z⟩ := narrow d j
  have b : -(r:ℝ)<0 := neg_neg_of_pos u
  obtain ⟨V,v,e,i⟩ := h _ (bundle_control (S:=S) (fun q w => (p q w).1)
    (Eventually.of_forall fun _ q i => (p q i).2 _) (-r) r) _ k
  refine ⟨V ×ˢ Ioo (-r) r,prod_mem_nhds v (Ioo_mem_nhds b u),
    (prod_mono e y).trans o,i.lift_prod _ ?_⟩
  rintro A _ ⟨a,E',w⟩
  let R := between (bundle S (-r) r) (-r) r
  have l : Moves R A := fun _ j => (w _ j).tracks
  obtain ⟨x,t⟩ := a.nonempty
  have I : ∀ y∈A,∀ t∈R y,t∈Ioo (-r) r ∧ (P y).eval t=0 :=
    fun _ _ _ m => ⟨m.1,(marked_interior (P:=P) m.1).mp m.2⟩
  have L := reached_stack c d z a E' l (LocalMap.const A (-r)) (LocalMap.const A r)
    (fun _ _ => b.trans u) (fun _ _ _ i => i.1) (l.count a.connected t) I
    (fixed_edge _) (fixed_edge _) b.le u.le
  rw [strip_const] at L
  exact L.mono fun _ sub e => ⟨e.1,e.2.2,bundle_status w sub e.1.connected e.2.1⟩

end

/-! ## Analytic access at the centre of the shooting chart -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {o : E} {f : ℝ → E} {r s : E → ℝ}
    {P : E → Polynomial ℝ} {m n : ℕ} {a b : ℝ}

theorem incident_tiling (o : Space n) : AtOrigin n o := by
  induction n with
  | zero =>
    intro B w U u
    have e : {o}∈𝓝 o := mem_of_superset univ_mem fun _ _ => Subsingleton.elim _ _
    obtain ⟨_,_,_,h⟩ := w.restrict
    refine ⟨{o},e,singleton_subset_iff.mpr (mem_of_mem_nhds u),Tiles.one
      ⟨point_box _ _,⟨fun _ => o,analyticAt_const,rfl,Eventually.of_forall fun _ => rfl⟩,?_⟩⟩
    intro x j
    have a : x=o := j
    subst x
    exact h.self_of_nhds {o} (mem_singleton o) (fun _ _ _ p _ q => by
      rw [mem_singleton_iff.mp p,mem_singleton_iff.mp q])
  | succ n ih =>
    intro B w U u
    obtain ⟨F,i,c,z⟩ := w.restrict
    obtain ⟨v,d,S,p,K,k,j⟩ := slant_model i c
    have t : Tendsto (slant o v) (𝓝 0) (𝓝 o) := by
      simpa only [slant_zero] using (slant_smooth o v).continuous.tendsto 0
    obtain ⟨V,l,M,L⟩ := center_cylinder (ih 0) p (inter_mem k (t (inter_mem u z)))
    have r : Tendsto (straighten o v) (𝓝 o) (𝓝 0) := by
      simpa only [straighten_zero] using (straighten_smooth o v).continuous.tendsto o
    refine ⟨slant o v '' V,mem_of_superset (r l)
      (fun x b => ⟨_,b,slant_straighten o (d 0) x⟩),
      image_subset_iff.mpr (fun _ b => (M b).2.1),L.image (slant_inj o (d 0)).injOn ?_⟩
    rintro A y ⟨b,⟨f,g,a,H⟩,Z⟩
    refine ⟨b.mapTo (local_of_smooth (slant_smooth _ _))
      (local_of_smooth (straighten_smooth _ _)) rfl (fun _ _ => straighten_slant _ (d 0) _),
      ⟨_,(slant_smooth o v).contDiffAt.analyticAt.comp g,?_,?_⟩,?_⟩
    · simp only [Function.comp_apply,a,slant_zero]
    · exact H.mono fun _ r => ⟨_,r,rfl⟩
    rintro _ ⟨x,h,rfl⟩
    exact (M (y h)).2.2 _ ⟨_,h,rfl⟩ (j A (fun _ e => (M (y e)).1) Z)

theorem endpoint_selection {D : Space n → Prop} {o : Space n} (c : Decides o D)
    (k : o∈closure {x | D x}) : Reaches o {x | D x} := by
  obtain ⟨V,v,_,ι,b,A,h,t,_⟩ := incident_tiling o _ c univ univ_mem
  obtain ⟨x,e,l⟩ := mem_closure_iff_nhds.mp k _ v
  obtain ⟨i,j⟩ := (t x).mp e
  obtain ⟨s,⟨f,g,a,w⟩,r⟩ := h i
  have u := uniform_local (D:=D) s.connected r
  exact ⟨f,g,a,w.mono fun _ d => (u x j _ d).mp l⟩

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.center_cylinder
#print axioms ClosedSimilarity.Preparation.PitchSet.incident_tiling
#print axioms ClosedSimilarity.Preparation.PitchSet.endpoint_selection
