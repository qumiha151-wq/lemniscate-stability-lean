import SolitonClassification.PitchSet.PitchCompact

/-! # Analytic families of closed profiles and the all-energy alternative -/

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

variable {p : Signature} {B b : ℝ} {m n : Marked}

theorem chart {S : Set Signature} (a : Box 4 S) (i : S ⊆ data B)
    (w : (readPitch '' S).Infinite) :
    ∃ (x y : ℝ) (n : ℤ) (p : ℝ → Signature),x<y ∧ AnalyticOnNhd ℝ p (Ioo x y) ∧
      ∀ t∈Ioo x y,p t∈data B ∧ readPitch (p t)=t ∧ total (p t)=n*(2*Real.pi) := by
  obtain ⟨_,⟨x,h,rfl⟩,_,⟨y,k,rfl⟩,neq⟩ := w.nontrivial
  rcases a.join x y h k with rfl|⟨g,c,rfl,rfl,m,_⟩
  · exact (neq rfl).elim
  obtain ⟨n,H,_⟩ := constant_winding isPreconnected_Icc ⟨0,left_mem_Icc.mpr zero_le_one⟩
    c.continuousOn (fun _ ht => (i (m ht)).1.1)
  let f := readPitch ∘ g
  have an : AnalyticOnNhd ℝ f (Icc (0:ℝ) 1) := fun t j =>
    ((ContinuousLinearMap.proj 1 : Signature →L[ℝ] ℝ).analyticAt (g t)).comp (c t j)
  obtain ⟨t,j,l⟩ := exists_deriv_eq_slope f (show (0:ℝ)<1 by norm_num)
    an.continuousOn
    (fun _ u => (an _ (Ioo_subset_Icc_self u)).differentiableAt.differentiableWithinAt)
  have d : deriv f t≠0 := by
    rw [l,sub_zero,div_one];exact sub_ne_zero.mpr neq.symm
  have A := an t (Ioo_subset_Icc_self j)
  let v := A.hasStrictDerivAt.localInverse f _ t d
  have b : AnalyticAt ℝ v (f t) := A.analyticAt_localInverse d
  have e : v (f t)=t := (A.hasStrictDerivAt.eventually_left_inverse d).self_of_nhds
  have z : ∀ᶠ u in 𝓝 (f t),AnalyticAt ℝ v u ∧ f (v u)=u ∧ v u∈Icc 0 1 :=
    b.eventually_analyticAt.and ((A.hasStrictDerivAt.eventually_right_inverse d).and
      (b.continuousAt.eventually (e.symm ▸ Icc_mem_nhds j.1 j.2)))
  obtain ⟨u,r,J,K⟩ := mem_nhds_iff_exists_Ioo_subset.mp z
  refine ⟨u,r,n,g ∘ v,J.1.trans J.2,fun s l => (c _ (K l).2.2).comp (K l).1,?_⟩
  exact fun _ l => ⟨i (m (K l).2.2),(K l).2.1,H _ (K l).2.2⟩

end

/-! ## Closed profiles analytic in pitch and normalized arclength -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature} {B b : ℝ} {m n : Marked}

def rotating (B : ℝ) := spectrum B \ {0}

theorem punctured (B : ℝ) :
    IsClosed (spectrum B) ∧ ∃ (ι : Type) (_ : Finite ι) (l r : ι → ℝ),
    (∀ i,l i≤r i) ∧ rotating B=⋃ i,Icc (l i) (r i) \ {0} := by
  obtain ⟨ι,d,l,r,j,h⟩ := closed_intervals B
  refine ⟨(compact B).isClosed,ι,d,l,r,j,?_⟩
  ext b;simp [rotating,h,exists_and_right]

def RealFamily (B : ℝ) :=
  ∃ (x y : ℝ) (n : ℤ) (p : ℝ → Signature),x<y ∧ AnalyticOnNhd ℝ p (Ioo x y) ∧
    AnalyticOnNhd ℝ (fun z : ℝ × ℝ => route (p z.1) (p z.1 0*z.2)) (Ioo x y ×ˢ univ) ∧
    Ioo x y ⊆ rotating B ∧
    ∀ t∈Ioo x y,total (p t)=n*(2*Real.pi) ∧ ∃ m : Marked,m.Anchored ∧
      ¬m.FlatBend ∧ bendingAction m.curve≤2*B ∧ m.rot=t ∧
      m.signature=p t ∧ route (p t)=m.physical

theorem family (w : (spectrum B).Infinite) : RealFamily B := by
  obtain ⟨ι,d,A,h,v,_⟩ := tiles B
  have W : ∃ i,(readPitch '' A i).Infinite := by
    by_contra! u
    apply w
    rw [spectrum_eq]
    apply (finite_iUnion u).subset
    rintro _ ⟨p,l,rfl⟩
    obtain ⟨i,b⟩ := (v p).mp l
    exact mem_iUnion.mpr ⟨i,_,b,rfl⟩
  obtain ⟨i,e⟩ := W
  obtain ⟨u,r,n,p,l,C,M⟩ := chart (B:=B) (h i) (fun x t => (v x).mpr ⟨i,t⟩) e
  have J : ∃ x y,x<y ∧ Ioo x y ⊆ Ioo u r \ {0} := by
    by_cases s : u<0
    · exact ⟨u,min 0 r,lt_min s l,fun _ z =>
        ⟨⟨z.1,(lt_min_iff.mp z.2).2⟩,(lt_min_iff.mp z.2).1.ne⟩⟩
    exact ⟨u,r,l,fun _ z => ⟨z,((le_of_not_gt s).trans_lt z.1).ne'⟩⟩
  obtain ⟨x,y,j,K⟩ := J
  refine ⟨x,y,n,p,j,C.mono (K.trans sdiff_subset),?_,?_,?_⟩
  · intro z hz
    have a : AnalyticAt ℝ (fun z : ℝ × ℝ => p z.1) z :=
      (C _ (K hz.1).1).comp analyticAt_fst
    have b : AnalyticAt ℝ (fun z : ℝ × ℝ => p z.1 0) z :=
      ((ContinuousLinearMap.proj 0 : Signature →L[ℝ] ℝ).analyticAt _).comp a
    exact (route_analytic.analyticOnNhd _ (mem_univ _)).comp
      (a.prod (b.mul analyticAt_snd))
  · intro t ht
    obtain ⟨k,q,_⟩ := M t (K ht).1
    refine ⟨?_,(K ht).2⟩
    rw [spectrum_eq];exact ⟨_,k,q⟩
  intro t ht
  obtain ⟨⟨⟨g,b⟩,j⟩,q,k⟩ := M t (K ht).1
  obtain ⟨m,a,s⟩ := realizes g.1 g.2.1
  refine ⟨k,m,a,?_,?_,?_,s,by rw [←s];exact from_anchor a⟩
  · exact mt (equilibrium_iff a).mpr (s.symm ▸ b)
  · have T : m.signature∈returns := by rw [s];exact ⟨g.1,g.2.1⟩
    rw [←action_intrinsic T ((normalized_iff a).mpr (Similar.refl m)),s]
    exact j
  · rw [←s] at q;exact q

end

/-! ## The countability alternative over all energy levels -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

def allPitches := {w | ∃ B,w∈rotating B}

theorem all_levels :
    allPitches.Countable ∨ ∃ B,RealFamily B := by
  by_cases h : ∀ n : ℕ,(spectrum n).Finite
  · left
    apply (countable_iUnion fun i => (h i).countable).mono
    rintro b ⟨K,⟨m,u,f,c,rfl⟩,_⟩
    obtain ⟨n,j⟩ := exists_nat_gt K
    exact mem_iUnion.mpr ⟨n,m,u,f,c.trans (by gcongr),rfl⟩
  push Not at h
  obtain ⟨n,e⟩ := h
  exact Or.inr ⟨n,family e⟩

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.chart
#print axioms ClosedSimilarity.Preparation.PitchSet.punctured
#print axioms ClosedSimilarity.Preparation.PitchSet.family
#print axioms ClosedSimilarity.Preparation.PitchSet.all_levels
