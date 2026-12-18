import SolitonClassification.Families.Roots

/-! # A compact family of root tests -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

def Pass (f : E × ℝ → ℝ) (B : Set (E × ℝ)) (x : E) (t : ℝ) :=
  f (x,t)=0 → (x,t)∈B ∧
    ∃ n : ℕ,(∀ j<n+1,vertical f j (x,t)=0) ∧ vertical f (n+1) (x,t)≠0

theorem window_sound (h : ContDiff ℝ ω f) (w : x∈Window f B a b)
    (e : t∈Ioo a b) : Pass f B x t := by
  intro z
  rcases w with c|c
  · exact (c t (Ioo_subset_Icc_self e) z).elim
  obtain ⟨n,⟨⟨y,s⟩,⟨l,r,k,p⟩,rfl⟩⟩ := mem_iUnion.mp c
  have i := Ioo_subset_Icc_self l
  have u := vertical_unique h y (n+1) i (Ioo_subset_Icc_self e) p r z
  subst t
  exact ⟨k,n,p,r s i⟩

theorem finite_pass (h : ContDiff ℝ ω f)
    (nf : ¬∀ s,f (x,s)=0) (b : f (x,t)=0 → (x,t)∈B) : Pass f B x t := by
  intro z
  let g (s : ℝ) := f (x,s)
  have q : ContDiff ℝ ω g := by unfold g;fun_prop
  have p : AnalyticOnNhd ℝ g univ := fun _ _ => q.contDiffAt.analyticAt
  have j : ¬∀ᶠ s in 𝓝 t,g s=0 := by
    intro e
    have m := p.eqOn_of_preconnected_of_eventuallyEq
      (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ t) e
    exact nf (fun s => m (mem_univ s))
  obtain ⟨n,l,r⟩ := finite_order (p t (mem_univ _)) z j
  exact ⟨b z,n,fun i e => (vertical_iterate h x i t).symm.trans (l i e),
    fun eq => r ((vertical_iterate h x _ t).trans eq)⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

theorem bracket (h : ContDiff ℝ ω f) {n : ℕ} (i : vertical f n (x,t)≠0) :
    ∃ a b : ℚ,t∈Ioo (a:ℝ) (b:ℝ) ∧ Clear f a b n x := by
  have c : Continuous (fun y : ℝ => vertical f n (x,y)) :=
    (vertical_smooth h n).continuous.comp (continuous_const.prodMk continuous_id)
  have o := isOpen_ne_fun c (continuous_const (y:=(0:ℝ)))
  obtain ⟨l,r,⟨tl,tr⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (x:=t) i)
  obtain ⟨a,j,k⟩ := exists_rat_btwn tl
  obtain ⟨b,m,d⟩ := exists_rat_btwn tr
  exact ⟨a,b,⟨k,m⟩,fun y hy => e ⟨j.trans_le hy.1,hy.2.trans_lt d⟩⟩

theorem window_exists (h : ContDiff ℝ ω f) (p : Pass f B x t) :
    ∃ a b : ℚ, t∈Ioo (a:ℝ) (b:ℝ) ∧ x∈Window f B a b := by
  by_cases e : f (x,t)=0
  · obtain ⟨l,n,r,k⟩ := p e
    obtain ⟨a,b,i,j⟩ := bracket h k
    exact ⟨a,b,i,Or.inr (mem_iUnion.mpr ⟨n,(x,t),⟨i,j,l,r⟩,rfl⟩)⟩
  · obtain ⟨a,b,i,j⟩ := bracket h (n:=0) e
    exact ⟨a,b,i,Or.inl j⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

/-- Only a finite list of windows is needed on each compact section.
The number of windows need not be known uniformly in the parameters. -/
theorem compact_cover {ι : Type} [Countable ι] {K : Set ℝ} (h : IsCompact K)
    {W : ι → Set ℝ} {A : ι → Set E} {p : E → ℝ → Prop}
    (o : ∀ i,IsOpen (W i)) (d : ∀ i,Tame (A i))
    (sound : ∀ x t i,t∈W i → x∈A i → p x t)
    (complete : ∀ x t,p x t → ∃ i,t∈W i ∧ x∈A i) :
    Tame {x | ∀ t∈K,p x t} := by
  classical
  let I := {J : Finset ι // K ⊆ ⋃ i ∈ J,W i}
  have w (J : I) : Tame {x | ∀ i∈J.val,x∈A i} :=
    Tame.conjunction (p:=fun i x => x∈A i) (Finset.finite_toSet J.val) d
  apply cover_union w
  intro x
  constructor
  · intro e
    let R := {i : ι // x∈A i}
    have b : K ⊆ ⋃ i : R,W i.val := by
      intro t ht
      obtain ⟨i,q,r⟩ := complete x t (e t ht)
      exact mem_iUnion.mpr ⟨⟨i,r⟩,q⟩
    obtain ⟨s,hk⟩ := h.elim_finite_subcover (fun i : R => W i.val) (fun i => o i.val) b
    let J := s.image Subtype.val
    have m : K ⊆ ⋃ i ∈ J,W i := by
      intro t ht
      obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (hk ht)
      exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,g⟩
    refine ⟨⟨J,m⟩,?_⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show j∈J from hj)
    exact i.property
  · rintro ⟨J,xj⟩ t ht
    obtain ⟨i,hi,g⟩ := mem_iUnion₂.mp (J.property ht)
    exact sound x t i g (xj _ hi)

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

theorem tame_pass [FiniteDimensional ℝ E]
    {K : Set ℝ} (c : IsCompact K) (h : ContDiff ℝ ω f) (k : Tame B) :
    Tame {x | ∀ t∈K,Pass f B x t} := by
  refine compact_cover (ι:=ℚ × ℚ) (W:=fun j => Ioo (j.1:ℝ) (j.2:ℝ))
    (A:=fun j => Window f B j.1 j.2) c (fun _ => isOpen_Ioo)
    (fun _ => window_tame h k _ _) (fun _ _ _ ht hx => window_sound h hx ht) ?_
  intro x t hx
  obtain ⟨a,b,q⟩ := window_exists h hx
  exact ⟨⟨a,b⟩,q⟩

/-- Comparisons at every zero on a compact interval, with no transversality
assumption or bound on the number of roots. -/
theorem test_all [FiniteDimensional ℝ E]
    {K : Set ℝ} {S : Set E} (c : IsCompact K) (h : ContDiff ℝ ω f)
    (k : Tame B) (s : Tame S) (nf : ∀ x∈S,¬∀ t,f (x,t)=0) :
    Tame {x | x∈S ∧ ∀ t∈K, f (x,t)=0 → (x,t)∈B} := by
  convert s.inter (tame_pass c h k) using 1
  ext x
  exact ⟨fun j => ⟨j.1,fun t ht => finite_pass h (nf x j.1) (j.2 t ht)⟩,
    fun j => ⟨j.1,fun t ht z => (j.2 t ht z).1⟩⟩

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.window_sound
#print axioms ClosedSimilarity.Families.finite_pass
#print axioms ClosedSimilarity.Families.window_exists
#print axioms ClosedSimilarity.Families.compact_cover
#print axioms ClosedSimilarity.Families.test_all
