import SolitonClassification.Families.Boundary

/-! # Disjoint analytic charts in finite dimension -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

def Below (n k : ℕ) : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ F < n → ∀ s : Set F,Cut s → Atlas k s

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} {x v : E} {k : ℕ}

def Ready (k : ℕ) (s : Set E) : Prop :=
  Cut s ∧ ∀ t ⊆ s,Cut t → Atlas k t

theorem step (ih : Below (Module.finrank ℝ E) k)
    (b : AnalyticAt ℝ h x) (z : h x=0) (r : fderiv ℝ h x v≠0) :
    ∃ W : Set E, IsOpen W ∧ x∈W ∧
      ∀ t ⊆ W,Cut t → (∀ y∈t,h y=0) → Atlas k t := by
  let a := fderiv ℝ h x
  let F := LinearMap.ker a.toLinearMap
  have m : Module.finrank ℝ F < Module.finrank ℝ E := by
    apply Submodule.finrank_lt
    intro e
    exact r (show v∈F by rw [show F=⊤ from e];trivial)
  let w := (a v)⁻¹ • v
  have r1 : a w=1 := by unfold w;rw [map_smul,smul_eq_mul];exact inv_mul_cancel₀ r
  obtain ⟨p,g,U,o,c,q,j⟩ := graph_at b b.differentiableAt.hasFDerivAt z r1
  obtain ⟨W,e,y,l⟩ := _root_.mem_nhds_iff.mp j
  refine ⟨W,y,l,?_⟩
  intro t sub ht d
  exact project o c q (fun _ hy => e (sub hy) (d _ hy)) ht (ih F m)

theorem regular {s : Set E} (ih : Below (Module.finrank ℝ E) k)
    (u : Cut s) (b : AnalyticOnNhd ℝ h s)
    (z : ∀ x∈s,h x=0) (r : ∀ x∈s,fderiv ℝ h x v≠0) :
    Cover (Ready k) s := by
  apply small_cover
  intro x hx
  obtain ⟨W,o,m,d⟩ := step ih (b _ hx) (z x hx) (r x hx)
  exact ⟨W,o,m,Assembly.one ⟨u.inter (Cut.of_open o),
      fun t sub p => d t (sub.trans inter_subset_right) p
        (fun y hy => z y (sub hy).1)⟩⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s V : Set E} {f : E → ℝ} {k : ℕ}

def stratum (s : Set E) (v : E) (f : E → ℝ) (n : ℕ) :=
  {x | x∈s ∧ jet v f n x=0 ∧ jet v f (n+1) x≠0}

theorem one_stratum (ih : Below (Module.finrank ℝ E) k)
    (u : Cut s) (a : AnalyticOnNhd ℝ f V) (o : IsOpen V) (p : s ⊆ V)
    (v : E) (n : ℕ) : Cover (Ready k) (stratum s v f n) := by
  have b (j : ℕ) : AnalyticOnNhd ℝ (jet v f j) V :=
    fun x hx => jet_analytic (a x hx) _ _
  let U := {x | x∈V ∧ jet v f (n+1) x≠0}
  have q : IsOpen U := open_pull (U:=({0} : Set ℝ)ᶜ) o
    (b (n+1)).continuousOn isClosed_singleton.isOpen_compl
  have e : Cut (stratum s v f n) := by
    have l : Cut {x | x∈U ∧ jet v f n x=0} :=
      ⟨U,_,q,fun x hx => b n x hx.1,fun _ => Iff.rfl⟩
    have d : stratum s v f n = s ∩ {x | x∈U ∧ jet v f n x=0} := by
      ext x
      exact ⟨fun j => ⟨j.1,⟨p j.1,j.2.2⟩,j.2.1⟩,
        fun j => ⟨j.1,j.2.2,j.2.1.2⟩⟩
    rw [d];exact u.inter l
  exact regular (h:=jet v f n) (v:=v) ih e
    (fun x hx => b n x (p hx.1)) (fun _ h => h.2.1) (fun _ h => h.2.2)

/-- The noninterior part is covered with at least one dimension removed. -/
theorem boundary_ready (ih : Below (Module.finrank ℝ E) k)
    (u : Cut s) (a : AnalyticOnNhd ℝ f V) (o : IsOpen V) (p : s ⊆ V) :
    Cover (Ready k) {x | x∈s ∧ f x=0 ∧ ¬∀ᶠ y in 𝓝 x,f y=0} := by
  let _ := FiniteDimensional.proper_real E
  obtain ⟨v,d⟩ := TopologicalSpace.exists_dense_seq E
  let S := {x | x∈s ∧ f x=0}
  have l : Cut S := by
    have m : Cut {x | x∈V ∧ f x=0} := ⟨V,f,o,a,fun _ => Iff.rfl⟩
    have y : S=s ∩ {x | x∈V ∧ f x=0} :=
      Set.ext (fun _ => ⟨fun h => ⟨h.1,p h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩)
    rw [y];exact u.inter m
  refine cover_union (fun i : ℕ × ℕ => one_stratum ih l a o (fun _ h => p h.1)
    (v i.1) i.2) ?_
  intro x
  constructor
  · rintro ⟨hx,z,b⟩
    obtain ⟨i,n,r⟩ := branch d a o (p hx) z b
    exact ⟨⟨i,n⟩,⟨hx,z⟩,r⟩
  · rintro ⟨⟨i,n⟩,⟨hx,z⟩,_,nz⟩
    refine ⟨hx,z,fun t => nz ?_⟩
    have y : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := t
    have j (m : ℕ) : jet (v i) f m =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      induction m with
      | zero => exact y
      | succ m r =>
        filter_upwards [r.fderiv (𝕜:=ℝ)] with b hb
        rw [jet_next,hb];simp
    exact (j (n+1)).eq_of_nhds

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {k : ℕ}

theorem lower (ih : Below (Module.finrank ℝ E) k) (u : Cut s) :
    Atlas k (s \ interior s) := by
  obtain ⟨V,f,p,g,r⟩ := u
  have h : s \ interior s={x | x∈s ∧ f x=0 ∧ ¬∀ᶠ y in 𝓝 x,f y=0} := by
    ext x
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨i,j⟩ := (r x).mp a
      refine ⟨a,j,fun z => b (mem_interior_iff_mem_nhds.mpr ?_)⟩
      filter_upwards [p.mem_nhds i,z] with t l q using (r t).mpr ⟨l,q⟩
    · rintro ⟨a,_,b⟩
      refine ⟨a,fun i => b ?_⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp i] with t l using ((r t).mp l).2
  rw [h]
  exact subordinate (boundary_ready ih ⟨V,f,p,g,r⟩ g p (fun x hx => ((r x).mp hx).1))

theorem from_lower (ih : Below (Module.finrank ℝ E) (Module.finrank ℝ E))
    (u : Cut s) : Atlas (Module.finrank ℝ E) s := by
  have j : Atlas (Module.finrank ℝ E) (interior s) :=
    Assembly.one (open_block isOpen_interior le_rfl)
  have a := j.on_or (lower ih u)
    (fun _ => disjoint_left.mpr (fun _ i b => b.2 i))
  rwa [Set.union_sdiff_cancel interior_subset] at a

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

theorem all_ranks (n : ℕ) : Below n (n-1) := by
  induction n with
  | zero =>
    intro F _ _ _ i
    exact absurd i (Nat.not_lt_zero _)
  | succ n ih =>
    intro F _ _ _ i s h
    rw [Nat.succ_sub_one]
    obtain e|e := (Nat.le_of_lt_succ i).eq_or_lt
    · subst n
      exact from_lower (fun G _ _ _ t a b => (ih G t a b).mono (Nat.sub_le _ _)) h
    · exact (ih F e s h).mono (Nat.sub_le _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E}

theorem Cut.atlas (p : Cut s) : Atlas (Module.finrank ℝ E) s :=
  all_ranks (Module.finrank ℝ E+1) E (Nat.lt_succ_self _) _ p

/-- Countable disjoint analytic charts with free parameters and a linear
readout. A set without interior always loses at least one dimension. -/
theorem Tame.atlas (p : Tame s) : Atlas (Module.finrank ℝ E) s :=
  p.split.bind (fun _ _ h => h.atlas)

theorem Tame.thin (p : Tame s) (i : interior s=∅) :
    Atlas (Module.finrank ℝ E-1) s := by
  apply p.split.bind
  intro t j u
  have l : interior t=∅ := Set.eq_empty_of_subset_empty
    ((interior_mono j).trans i.le)
  simpa only [l,sdiff_empty] using lower (all_ranks _) u

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.step
#print axioms ClosedSimilarity.Families.regular
#print axioms ClosedSimilarity.Families.one_stratum
#print axioms ClosedSimilarity.Families.boundary_ready
#print axioms ClosedSimilarity.Families.lower
#print axioms ClosedSimilarity.Families.from_lower
#print axioms ClosedSimilarity.Families.Tame.atlas
#print axioms ClosedSimilarity.Families.Tame.thin
