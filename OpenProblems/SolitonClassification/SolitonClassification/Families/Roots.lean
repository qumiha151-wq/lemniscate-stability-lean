import SolitonClassification.Families.Projection

/-! # Zeros of finite multiplicity -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

theorem next_zero {f g : ℝ → ℝ} {a b t s : ℝ} (d : ∀ u, HasDerivAt f (g u) u)
    (t1 : t∈Icc a b) (s1 : s∈Icc a b) (i : s≠t) (p : f t=0) (q : f s=0) :
    ∃ r∈Icc a b,r≠t ∧ g r=0 := by
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun u => (d u).continuousAt)
  rcases i.lt_or_gt with h|h
  · obtain ⟨r,z,e⟩ := exists_hasDerivAt_eq_zero h c.continuousOn
      (q.trans p.symm) (fun u _ => d u)
    exact ⟨r,⟨s1.1.trans z.1.le,z.2.le.trans t1.2⟩,z.2.ne,e⟩
  · obtain ⟨r,z,e⟩ := exists_hasDerivAt_eq_zero h c.continuousOn
      (p.trans q.symm) (fun u _ => d u)
    exact ⟨r,⟨t1.1.trans z.1.le,z.2.le.trans s1.2⟩,z.1.ne',e⟩

/-- Higher-order Rolle, also for a zero at either endpoint. -/
theorem single_zero {f : ℕ → ℝ → ℝ} {a b t s : ℝ}
    (d : ∀ n u, HasDerivAt (f n) (f (n+1) u) u) (m : ℕ)
    (t1 : t∈Icc a b) (s1 : s∈Icc a b)
    (z : ∀ n<m,f n t=0) (w : ∀ r∈Icc a b,f m r≠0) (r : f 0 s=0) : s=t := by
  by_contra i
  have e : ∀ n ≤ m,∃ y∈Icc a b,y≠t ∧ f n y=0 := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s,s1,i,r⟩
    | succ n ih =>
      intro l
      obtain ⟨y,q,j,k⟩ := ih (Nat.le_of_succ_le l)
      exact next_zero (d n) t1 q j (z n l) k
  obtain ⟨y,q,_,k⟩ := e m le_rfl
  exact w y q k

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

def fiber (x : E) (t : ℝ) := (x,t)

theorem fiber_deriv (x : E) (t : ℝ) : HasDerivAt (fiber x) (up E) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)

def vertical (f : E × ℝ → ℝ) (n : ℕ) := jet (up E) f n

theorem vertical_smooth (h : ContDiff ℝ ω f) (n : ℕ) :
    ContDiff ℝ ω (vertical f n) :=
  contDiff_iff_contDiffAt.mpr (fun _ => (jet_analytic h.contDiffAt.analyticAt _ _).contDiffAt)

theorem vertical_d (h : ContDiff ℝ ω f) (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y => vertical f n (x,y)) (vertical f (n+1) (x,t)) t :=
  ((vertical_smooth h n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (fiber_deriv x t)

theorem vertical_iterate (h : ContDiff ℝ ω f) (x : E) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun y => f (x,y)) t=vertical f n (x,t) :=
  jet_along (f:=f) (fiber_deriv x) isOpen_univ (fun _ _ => h.contDiffAt.analyticAt)
    n t (mem_univ _)

theorem vertical_unique (h : ContDiff ℝ ω f) (x : E) (n : ℕ) {s : ℝ}
    (t1 : t∈Icc a b) (s1 : s∈Icc a b) (l : ∀ j<n,vertical f j (x,t)=0)
    (u : ∀ r∈Icc a b,vertical f n (x,r)≠0) (q : f (x,s)=0) : s=t :=
  single_zero (vertical_d h x) n t1 s1 l u q

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

/-- Exclusion on a *closed* interval is stable under perturbations
of the parameters. -/
def Clear (f : E × ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : E) :=
  ∀ t∈Icc a b,vertical f n (x,t)≠0

theorem clear_open (h : ContDiff ℝ ω f) (a b : ℝ) (n : ℕ) :
    IsOpen {x | Clear f a b n x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have o := isOpen_ne_fun (vertical_smooth h n).continuous
    (continuous_const (y:=(0:ℝ)))
  have i : ({x} : Set E) ×ˢ Icc a b ⊆ {y | vertical f n y≠0} := by
    rintro ⟨z,t⟩ ⟨rfl,e⟩;exact hx t e
  obtain ⟨U,V,A,_,B,C,D⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc o i
  filter_upwards [A.mem_nhds (B (mem_singleton x))] with p hp
  exact fun t ht => D (show (p,t)∈U ×ˢ V from ⟨hp,C ht⟩)

theorem zero_prefix (h : ContDiff ℝ ω f) (n : ℕ) :
    Tame {y | ∀ j<n,vertical f j y=0} :=
  Tame.conjunction (J:=Iio n) (p:=fun j y => vertical f j y=0)
    (finite_Iio _) (fun j => Tame.equation (vertical_smooth h j))

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ} {B : Set (E × ℝ)} {a b t : ℝ} {x : E}

def Mark (f : E × ℝ → ℝ) (B : Set (E × ℝ)) (a b : ℝ) (n : ℕ) :=
  {y : E × ℝ | y.2 ∈ Ioo a b ∧ Clear f a b (n+1) y.1 ∧ y∈B ∧
    ∀ j<n+1,vertical f j y=0}

theorem tame_mark (h : ContDiff ℝ ω f) (k : Tame B) (a b : ℝ) (n : ℕ) :
    Tame (Mark f B a b n) := by
  have o : IsOpen {y : E × ℝ | y.2 ∈ Ioo a b} := isOpen_Ioo.preimage continuous_snd
  have p : IsOpen {y : E × ℝ | Clear f a b (n+1) y.1} :=
    (clear_open h a b (n+1)).preimage continuous_fst
  exact (Tame.opened o).inter ((Tame.opened p).inter (k.inter (zero_prefix h (n+1))))

theorem tame_projection [FiniteDimensional ℝ E] (h : ContDiff ℝ ω f) (k : Tame B)
    (a b : ℝ) (n : ℕ) : Tame (Prod.fst '' Mark f B a b n) := by
  apply (tame_mark h k a b n).project_zero (h:=vertical f n)
  · exact fun _ _ => (vertical_smooth h n).contDiffAt.analyticAt
  · exact fun _ hy => hy.2.2.2 _ (Nat.lt_succ_self _)
  · exact fun y hy => hy.2.1 y.2 (Ioo_subset_Icc_self hy.1)

def Window (f : E × ℝ → ℝ) (B : Set (E × ℝ)) (a b : ℝ) :=
  {x | Clear f a b 0 x} ∪ ⋃ n : ℕ,Prod.fst '' Mark f B a b n

theorem window_tame [FiniteDimensional ℝ E] (h : ContDiff ℝ ω f) (k : Tame B)
    (a b : ℝ) : Tame (Window f B a b) :=
  (Tame.opened (clear_open h a b 0)).union
    (cover_union (tame_projection h k a b) (fun _ => mem_iUnion))

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.single_zero
#print axioms ClosedSimilarity.Families.vertical_unique
#print axioms ClosedSimilarity.Families.clear_open
#print axioms ClosedSimilarity.Families.zero_prefix
#print axioms ClosedSimilarity.Families.tame_projection
#print axioms ClosedSimilarity.Families.window_tame
