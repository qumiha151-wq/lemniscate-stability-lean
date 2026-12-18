import SolitonClassification.Moduli.Classes

/-! # Analytic continuation excludes full level patches -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open Families (cube)

/-- At the given value the level is locally a graph over the four
coordinates retained after forgetting the traversal length. -/
def VerticalGraph (f : Signature → ℝ) (p : Signature) :=
  ∃ g : Quad → Signature, AnalyticAt ℝ g (Shooting.cut p) ∧
    (∀ᶠ x in 𝓝 (Shooting.cut p), Shooting.cut (g x)=x ∧ f (g x)=f p) ∧
    (∀ᶠ q in 𝓝 p, f q=f p → g (Shooting.cut q)=q)

theorem graph_open_map {n : ℕ} {u v : Space n → Space n} {x : Space n}
    (a : AnalyticAt ℝ u x) (c : AnalyticAt ℝ v (u x))
    (z : v ∘ u =ᶠ[𝓝 x] id) :
    Filter.map u (𝓝 x)=𝓝 (u x) := by
  have l := (c.differentiableAt.hasFDerivAt.comp x a.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq z)
  have inv : Function.LeftInverse (fderiv ℝ v (u x)) (fderiv ℝ u x) :=
    fun p => DFunLike.congr_fun l p
  have surj := LinearMap.surjective_of_injective
    (f:=(fderiv ℝ u x).toLinearMap) inv.injective
  have smooth : ContDiffAt ℝ ω u x := a.contDiffAt
  exact (smooth.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr surj)

/-- In full dimension the projection of a chart to the four retained
coordinates is locally onto. Its lift therefore fills a relative
neighbourhood in the level set. -/
theorem graph_level_open {A : Set Signature} {f : Signature → ℝ}
    {u : Space 4 → Signature} {v : Signature → Space 4} {x : Space 4}
    (a : LocalMap u (cube 4)) (b : LocalMap v A) (e : u '' cube 4=A)
    (r : ∀ y∈cube 4,v (u y)=y) (i : x∈cube 4)
    (h : ∀ q∈A,f q=f (u x)) (s : VerticalGraph f (u x)) :
    ∀ᶠ q in 𝓝 (u x), f q=f (u x) → q∈A := by
  have m : MapsTo u (cube 4) A := image_subset_iff.mp e.le
  have c := a.opened (cube_open _) x i
  obtain ⟨D,k,t⟩ := b _ (m i)
  obtain ⟨g,l,_,w⟩ := s
  have j : g (Shooting.cut (u x))=u x := w.self_of_nhds rfl
  have d : AnalyticAt ℝ D (g (Shooting.cut (u x))) := by rw [j];exact k
  have z : Tendsto u (𝓝 x) (𝓝[A] (u x)) := by
    have p := (a.cont x i).tendsto_nhdsWithin m
    rw [(cube_open _).nhdsWithin_eq i] at p
    exact p
  have lift : ∀ᶠ y in 𝓝 x,g (Shooting.cut (u y))=u y ∧ u y∈A := by
    filter_upwards [c.continuousAt.eventually w,(cube_open _).mem_nhds i] with y hy iy
    exact ⟨hy (h _ (m iy)),m iy⟩
  have recovers : (D ∘ g) ∘ (Shooting.cut ∘ u) =ᶠ[𝓝 x] id := by
    filter_upwards [lift,z.eventually t,(cube_open _).mem_nhds i] with y hy ty iy
    change D (g (Shooting.cut (u y)))=y
    rw [hy.1,ty,r _ iy]
  have eq := graph_open_map (n:=4) (x:=x) (u:=Shooting.cut ∘ u) (v:=D ∘ g)
    (Families.cut_smooth.contDiffAt.analyticAt.comp c) (d.comp l) recovers
  have fill : ∀ᶠ p in 𝓝 (Shooting.cut (u x)),g p∈A := by
    change ∀ᶠ p in 𝓝 ((Shooting.cut ∘ u) x),g p∈A
    rw [←eq,Filter.eventually_map]
    filter_upwards [lift] with y hy
    exact hy.1.symm ▸ hy.2
  filter_upwards [w,(Families.cut_smooth.continuous.tendsto (u x)).eventually fill]
    with q hq aq vq
  rwa [hq vq] at aq

theorem Box.graph_rank {A : Set Signature} {f : Signature → ℝ}
    (b : Box 4 A) (h : ∀ p∈A,∀ q∈A,f q=f p) (v : ∀ p∈A,VerticalGraph f p) :
    Box 3 A ∨ ∃ p∈A,∀ᶠ q in 𝓝 p,f q=f p → q∈A := by
  obtain ⟨p,j⟩ := b.nonempty
  obtain ⟨d,i,t⟩ := b
  by_cases k : d≤3
  · exact Or.inl ⟨d,k,t⟩
  have z : d=4 := by omega
  subst d
  obtain ⟨u,w,a,c,e,r⟩ := t
  obtain ⟨x,m,rfl⟩ := e.ge j
  exact Or.inr ⟨_,j,graph_level_open a c e r m (h _ j) (v _ j)⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

variable {f : Signature → ℝ} {c : ℝ}

/-- Points at which the whole local level of an observable closes. -/
def fullLevel (f : Signature → ℝ) (c : ℝ) :=
  {p | p∈returns ∧ f p=c ∧ ∀ᶠ q in 𝓝 p,f q=c → residualSq q=0}

theorem fullLevel_open (v : ∀ p∈fullLevel f c,VerticalGraph f p) :
    IsOpen (Shooting.cut '' fullLevel f c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,h,rfl⟩
  obtain ⟨g,a,k,m⟩ := v p h
  have b : Tendsto g (𝓝 (Shooting.cut p)) (𝓝 p) := by
    simpa only [m.self_of_nhds rfl] using a.continuousAt.tendsto
  have e : ∀ᶠ q : Signature in 𝓝 p,0<q 0 :=
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds h.1.1)
  filter_upwards [b.eventually e,b.eventually h.2.2.eventually_nhds,k] with x i j l
  have d := l.2.trans h.2.1
  exact ⟨g x,⟨⟨i,j.self_of_nhds d⟩,d,j⟩,l.1⟩

theorem flat_graph {g : Quad → Signature} (i : p∈closure (fullLevel f c))
    (d : f p=c) (a : AnalyticAt ℝ g (Shooting.cut p))
    (k : ∀ᶠ x in 𝓝 (Shooting.cut p),Shooting.cut (g x)=x ∧ f (g x)=f p)
    (m : ∀ᶠ q in 𝓝 p,f q=f p → g (Shooting.cut q)=q) :
    ∀ᶠ x in 𝓝 (Shooting.cut p),residualSq (g x)=0 := by
  let r := residualSq ∘ g
  have t : AnalyticAt ℝ r (Shooting.cut p) :=
    (residual_analytic _ (mem_univ _)).comp a
  obtain ⟨δ,l,b⟩ := Metric.mem_nhds_iff.mp t.eventually_analyticAt
  have o := ball_mem_nhds (Shooting.cut p) l
  have u := cut_smooth.continuous.continuousAt (x:=p)
  obtain ⟨q,j,w,h,z,y⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    (m.and (u.eventually (a.eventually_analyticAt.and
      (k.eventually_nhds.and (show ∀ᶠ x in 𝓝 (Shooting.cut p),x∈ball (Shooting.cut p) δ from o)))))).exists
  have e := w (j.2.1.trans d.symm)
  have v := h.continuousAt.tendsto
  rw [e] at v
  have eq : r =ᶠ[𝓝 (Shooting.cut q)] (fun _ => 0) := by
    filter_upwards [v.eventually j.2.2,z] with x s n using s (n.2.trans d)
  have an : AnalyticOnNhd ℝ r (ball (Shooting.cut p) δ) := fun _ i => b i
  exact Filter.eventually_of_mem o fun _ h =>
    an.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (convex_ball _ _).isPreconnected y eq h

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

variable {f : Signature → ℝ} {c : ℝ}

/-- The locally full part is closed. At a limit point the return
equation holds identically on the implicit graph by analytic continuation. -/
theorem fullLevel_closed (a : Continuous f) (z : ∀ p : Signature,p 0=0 → f p=0)
    (pos : 0<c) (v : ∀ p∈returns,VerticalGraph f p) : IsClosed (fullLevel f c) := by
  apply isClosed_of_closure_subset
  intro p i
  have l : 0≤p 0 :=
    closure_minimal (show fullLevel f c ⊆ {q : Signature | 0≤q 0} from fun _ t => t.1.1.le)
      (isClosed_le continuous_const (continuous_apply 0)) i
  have d : f p=c := closure_minimal (show fullLevel f c ⊆ {q | f q=c} from fun _ t => t.2.1)
    (isClosed_eq a continuous_const) i
  have b : p∈returns := by
    refine ⟨lt_of_le_of_ne l (fun e => pos.ne ((z p e.symm).symm.trans d)),?_⟩
    exact closure_minimal (show fullLevel f c ⊆ {q | residualSq q=0} from fun _ t => t.1.2)
      (isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
        (residual_analytic x (mem_univ x)).continuousAt) continuous_const) i
  obtain ⟨g,r,k,m⟩ := v p b
  refine ⟨b,d,?_⟩
  filter_upwards [m,cut_smooth.continuous.continuousAt.eventually
    (flat_graph i d r k m)] with q e h t
  rwa [e (t.trans d.symm)] at h

theorem cut_closed (a : IsClosed S) (l : ∀ p∈S,p 0∈Icc (0:ℝ) M) :
    IsClosed (Shooting.cut '' S) := by
  have j : Continuous (fun y : Quad × ℝ => attach y.1 y.2) := by
    apply continuous_pi
    intro i;fin_cases i <;> simp [attach] <;> fun_prop
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  have u : ∀ᶠ y in 𝓝 x,∀ t∈Icc (0:ℝ) M,attach y t∉S := by
    apply tube isCompact_Icc
    intro t _
    rw [←nhds_prod_eq]
    exact j.continuousAt.eventually (a.isOpen_compl.mem_nhds
      (show attach x t ∈ Sᶜ from fun d => h ⟨_,d,cut_attach x t⟩))
  filter_upwards [u] with y e
  rintro ⟨q,i,rfl⟩
  exact e (q 0) (l q i) (by rwa [attach_cut])

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

variable {f : Signature → ℝ} {c : ℝ}

theorem straight_excluded : (0:Quad)∉Shooting.cut '' returns := by
  rintro ⟨p,⟨l,e⟩,k⟩
  have b := attach_cut p
  rw [k] at b
  rw [←b] at e
  have t : Shooting.cut (attach 0 (p 0))=Shooting.cut lineData := by
    rw [cut_attach];funext i;fin_cases i <;> norm_num +decide [Shooting.cut,lineData]
  have z := (return_iff _).mp e
  rw [same_route t] at z
  have d (s : ℝ) : HasDerivAt straight (F (Shooting.coeff lineData) (straight s)) s := by
    rw [hasDerivAt_pi]
    intro i
    cases i <;> norm_num +decide [field,F,Shooting.coeff,lineData,straight,last] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _
  have m : initial lineData=straight 0 := by
    funext i;cases i <;> norm_num +decide [initial,lineData,straight]
  rw [route,m,sole d] at z
  have r := congrFun z .x
  norm_num +decide [straight,attach,initial] at r
  exact l.ne' r

theorem no_full_level (a : Continuous f) (z : ∀ p : Signature,p 0=0 → f p=0)
    (pos : 0<c) (v : ∀ p∈returns,VerticalGraph f p)
    (l : ∀ p∈returns,f p=c → p 0≤M) : fullLevel f c=∅ := by
  have k : IsClopen (Shooting.cut '' fullLevel f c) :=
    ⟨cut_closed (M:=M) (fullLevel_closed a z pos v) (fun p e =>
      ⟨e.1.1.le,l p e.1 e.2.1⟩),fullLevel_open (fun p i => v p i.1)⟩
  rcases isClopen_iff.mp k with b|b
  · exact image_eq_empty.mp b
  exact (straight_excluded (image_mono (show fullLevel f c ⊆ returns from
    fun _ j => j.1) (b.ge (mem_univ _)))).elim

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.graph_open_map
#print axioms ClosedSimilarity.Preparation.graph_level_open
#print axioms ClosedSimilarity.Preparation.Box.graph_rank
#print axioms ClosedSimilarity.Preparation.fullLevel_open
#print axioms ClosedSimilarity.Preparation.flat_graph
#print axioms ClosedSimilarity.Preparation.fullLevel_closed
#print axioms ClosedSimilarity.Preparation.cut_closed
#print axioms ClosedSimilarity.Preparation.straight_excluded
#print axioms ClosedSimilarity.Preparation.no_full_level
