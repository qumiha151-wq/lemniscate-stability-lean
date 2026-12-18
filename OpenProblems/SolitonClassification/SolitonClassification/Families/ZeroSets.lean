import SolitonClassification.Families.Assembly

/-! # Analytic zero sets with open restrictions -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local equation, including arbitrary open conditions. -/
def Cut (s : Set E) : Prop :=
  ∃ (V : Set E) (f : E → ℝ), IsOpen V ∧ AnalyticOnNhd ℝ f V ∧
    ∀ x,x∈s ↔ x∈V ∧ f x=0

abbrev Tame (s : Set E) := Cover Cut s

namespace Cut
variable {s t : Set E}

theorem of_open (h : IsOpen s) : Cut s :=
  ⟨s,fun _ => 0,h,fun _ _ => analyticAt_const,by simp⟩

theorem inter (p : Cut s) (q : Cut t) : Cut (s ∩ t) := by
  obtain ⟨U,f,a,b,c⟩ := p
  obtain ⟨V,g,d,e,k⟩ := q
  refine ⟨U ∩ V,fun x => f x^2+g x^2,a.inter d,
    fun x hx => ((b x hx.1).pow _).add ((e x hx.2).pow _),?_⟩
  intro x
  rw [mem_inter_iff,c,k,mem_inter_iff]
  dsimp only
  constructor
  · rintro ⟨⟨u,r⟩,v,j⟩;exact ⟨⟨u,v⟩,by rw [r,j];ring⟩
  · rintro ⟨⟨u,v⟩,r⟩;exact ⟨⟨u,by nlinarith [sq_nonneg (g x)]⟩,v,
      by nlinarith [sq_nonneg (f x)]⟩

theorem tame (p : Cut s) : Tame s := Assembly.one p

end Cut

theorem Tame.inter {s t : Set E} (p : Tame s) (q : Tame t) : Tame (s ∩ t) :=
  Assembly.inter (fun _ _ => Cut.inter) p q

theorem Tame.union {s t : Set E} (p : Tame s) (q : Tame t) : Tame (s ∪ t) :=
  p.on_or q False.elim

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

/-- Local presentations can be selected countably, even if the set
is neither closed nor bounded. -/
theorem local_cover {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    {s : Set E} {P : Set E → Prop}
    (h : ∀ x ∈ s,∃ t ⊆ s,t ∈ 𝓝[s] x ∧ Cover P t) : Cover P s := by
  have k (x : s) := h x.1 x.2
  choose t sub a b using k
  have i (x : s) : Subtype.val ⁻¹' t x ∈ 𝓝 x := by
    have u : Tendsto (fun y : s => (y:E)) (𝓝 x) (𝓝[s] x.1) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall (fun y => y.2)⟩
    exact u (a x)
  obtain ⟨J,c,d⟩ := TopologicalSpace.countable_cover_nhds i
  let _ := c.to_subtype
  refine cover_union (fun j : J => b j.1) ?_
  intro x
  constructor
  · intro hx
    have z : (⟨x,hx⟩ : s) ∈ ⋃ y ∈ J, Subtype.val ⁻¹' t y := d.symm ▸ mem_univ _
    obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp z
    exact ⟨⟨j,hj⟩,xj⟩
  · exact fun ⟨j,hj⟩ => sub j.1 hj

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V s : Set E}

theorem small_cover {P : Set E → Prop}
    (h : ∀ x ∈ s,∃ W : Set E, IsOpen W ∧ x∈W ∧ Cover P (s ∩ W)) : Cover P s := by
  let _ := FiniteDimensional.proper_real E
  apply local_cover
  intro x hx
  obtain ⟨W,o,m,k⟩ := h x hx
  exact ⟨_,inter_subset_left,inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (o.mem_nhds m)),k⟩

theorem choose_window (p : IsOpen V) {x : E} (hx : x∈V) :
    ∃ f : E → ℝ, ContDiff ℝ ω f ∧ f x>0 ∧ {y | f y>0} ⊆ V := by
  let n := Module.finrank ℝ E
  let a : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨r,rp,rb⟩ := Metric.isOpen_iff.mp (a.toHomeomorph.isOpenMap V p) (a x)
    ⟨x,hx,rfl⟩
  refine ⟨fun y => r^2-‖a y-a x‖^2,
    contDiff_const.sub ((a.contDiff.sub contDiff_const).norm_sq ℝ),?_,?_⟩
  · simpa using sq_pos_of_pos rp
  · intro y hy
    have j : a y ∈ Metric.ball (a x) r := by
      rw [mem_ball,dist_eq_norm]
      change 0 < r^2-‖a y-a x‖^2 at hy
      nlinarith
    obtain ⟨z,hz,e⟩ := rb j
    exact a.injective e ▸ hz

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V s : Set E}

omit [NormedSpace ℝ E] in
theorem open_pull {F : Type} [TopologicalSpace F] {g : E → F} {U : Set F}
    (p : IsOpen V) (g' : ContinuousOn g V) (o : IsOpen U) :
    IsOpen {x | x∈V ∧ g x ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,r⟩
  exact inter_mem (p.mem_nhds m) ((g'.continuousAt (p.mem_nhds m)) (o.mem_nhds r))

/-- The boundary of the chosen window is itself an analytic equation. -/
theorem complement_window {W : Set E} {q : E → ℝ} (w : ContDiff ℝ ω q)
    (e : W={x | 0<q x}) : Split Cut Wᶜ := by
  have a : IsOpen {x | q x<0} := isOpen_lt w.continuous continuous_const
  have b : Cut {x | q x=0} := ⟨univ,q,isOpen_univ,fun _ _ => w.contDiffAt.analyticAt,by simp⟩
  have z : Wᶜ={x | q x<0} ∪ {x | q x=0} := by
    ext x;rw [e];simp [le_iff_lt_or_eq]
  rw [z]
  exact (Assembly.one (Cut.of_open a)).on_or (Assembly.one b)
    (fun _ => disjoint_left.mpr (fun _ x y => (ne_of_lt x) y))

variable [FiniteDimensional ℝ E]

theorem cut_windows (h : Cut s) : Cover (fun a : Set E => Cut a ∧ Split Cut aᶜ) s := by
  obtain ⟨V,f,p,g,r⟩ := h
  apply small_cover
  intro x hx
  obtain ⟨q,w,b,d⟩ := choose_window p ((r x).mp hx).1
  let W := {x | 0<q x}
  have o : IsOpen W := isOpen_lt continuous_const w.continuous
  have m : IsOpen {x | x∈W ∧ f x≠0} :=
    open_pull (U:=({0} : Set ℝ)ᶜ) o (g.continuousOn.mono d) isClosed_singleton.isOpen_compl
  have e : (s ∩ W)ᶜ=Wᶜ ∪ {x | x∈W ∧ f x≠0} := by
    ext y;simp only [mem_compl_iff,mem_inter_iff,mem_union,mem_ofPred_eq,r]
    by_cases i : y∈W
    · have j := d i;tauto
    · tauto
  refine ⟨W,o,b,Assembly.one ⟨Cut.inter ⟨V,f,p,g,r⟩ (Cut.of_open o),?_⟩⟩
  rw [e]
  exact (complement_window w rfl).on_or (Assembly.one (Cut.of_open m))
    (fun _ => disjoint_left.mpr (fun _ h1 h2 => h1 h2.1))

theorem Tame.split (h : Tame s) : Split Cut s :=
  split_cover (fun _ _ => Cut.inter) (h.bind (fun _ _ m => cut_windows m))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V s : Set E}

theorem Cut.pull {t : Set F} {g : E → F} (h : Cut t)
    (o : IsOpen V) (an : AnalyticOnNhd ℝ g V) : Cut {x | x∈V ∧ g x∈t} := by
  obtain ⟨U,f,p,b,r⟩ := h
  refine ⟨{x | x∈V ∧ g x∈U},f ∘ g,open_pull o an.continuousOn p,?_,?_⟩
  · exact fun x hx => (b (g x) hx.2).comp (an x hx.1)
  · intro x;simp only [mem_ofPred_eq,r,Function.comp_apply,and_assoc]

theorem Tame.pull {t : Set F} {g : E → F} (h : Tame t)
    (o : IsOpen V) (an : AnalyticOnNhd ℝ g V) : Tame {x | x∈V ∧ g x∈t} := by
  obtain ⟨ι,c,a,p,m,_⟩ := h
  let _ := c
  exact cover_union (fun i => ((p i).pull o an).tame)
    (fun x => by simp only [mem_ofPred_eq,m,exists_and_left])

variable [FiniteDimensional ℝ E]

/-- A chart may be shrunk by imposing any additional analytic equation.
This makes it possible to carry local charts through the overlap removal. -/
theorem subordinate {P : Set E → Prop}
    (h : Cover (fun a : Set E => Cut a ∧ ∀ b ⊆ a,Cut b → Split P b) s) : Split P s := by
  have q : Cover (fun a : Set E => Split Cut aᶜ ∧ Cut a ∧
      ∀ b ⊆ a,Cut b → Split P b) s := by
    apply h.bind
    intro t _ k
    exact (cut_windows k.1).mono (fun _ j r => ⟨r.2,r.1,fun _ l => k.2 _ (l.trans j)⟩)
  obtain ⟨ι,c,a,p,e,_⟩ := q
  let _ := c
  apply disjointize e
  intro i J t
  have y := finite_cut (Assembly.one (p i).2.1) (fun j => (p j).1)
    (fun _ _ => Cut.inter) t
  exact y.bind (fun _ sub k => (p i).2.2 _ (fun _ hx => (sub hx).1) k)

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.Cut.inter
#print axioms ClosedSimilarity.Families.local_cover
#print axioms ClosedSimilarity.Families.choose_window
#print axioms ClosedSimilarity.Families.Tame.split
#print axioms ClosedSimilarity.Families.Cut.pull
#print axioms ClosedSimilarity.Families.Tame.pull
#print axioms ClosedSimilarity.Families.subordinate
