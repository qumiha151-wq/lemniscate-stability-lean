import SolitonClassification.Preparation.Vanishing

/-! # A common regular direction transverse to every face -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

theorem common_ball (i : F.Finite) (a : ∀ f∈F,AnalyticAt ℝ f o) :
    ∃ r>0,∀ f∈F,AnalyticOnNhd ℝ f (ball o r) := by
  have v : ∀ᶠ y in 𝓝 o,∀ f∈F,AnalyticAt ℝ f y :=
    (eventually_all_finite i).mpr fun f e => (a f e).eventually_analyticAt
  obtain ⟨r,p,q⟩ := eventually_nhds_iff_ball.mp v
  exact ⟨r,p,fun _ h _ e => q _ e _ h⟩

theorem open_decide (a : AnalyticOnNhd ℝ f (ball o r)) (p : 0 < r)
    (e : IsOpen V) (d : V ⊆ ball o r) (k : V.Nonempty) :
    ∃ U ⊆ V,IsOpen U ∧ U.Nonempty ∧ ∀ y∈U,f y=0 → ∀ᶠ z in 𝓝 o,f z=0 := by
  by_cases u : ∀ y∈V,f y=0
  · refine ⟨V,subset_rfl,e,k,?_⟩
    intro y hy _
    have t : f =ᶠ[𝓝 y] fun _ => 0 := (e.eventually_mem hy).mono u
    have w := a.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) (convex_ball o r).isPreconnected (d hy) t
    exact Filter.mem_of_superset (ball_mem_nhds o p) fun _ j => w j
  · push Not at u
    obtain ⟨y,h,w⟩ := u
    have z := ((a y (d h)).continuousAt.eventually_ne w).and (e.eventually_mem h)
    obtain ⟨U,i,b,c⟩ := _root_.mem_nhds_iff.mp z
    exact ⟨U,fun _ l => (i l).2,b,⟨y,c⟩,fun _ l j => ((i l).1 j).elim⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

theorem open_avoid (i : F.Finite) (p : 0<r) (a : ∀ f∈F,AnalyticOnNhd ℝ f (ball o r)) :
    ∃ U ⊆ ball o r,IsOpen U ∧ U.Nonempty ∧
      ∀ f∈F,∀ y∈U,f y=0 → ∀ᶠ z in 𝓝 o,f z=0 := by
  induction F,i using Set.Finite.induction_on with
  | empty => exact ⟨_,subset_rfl,isOpen_ball,⟨_,mem_ball_self p⟩,by simp⟩
  | @insert f F _ _ ih =>
    obtain ⟨V,k,e,j,b⟩ := ih (fun g t => a g (mem_insert_of_mem _ t))
    obtain ⟨U,d,u,l,w⟩ := open_decide (a f (mem_insert _ _)) p e k j
    refine ⟨U,d.trans k,u,l,?_⟩
    intro g h y t
    rcases h with rfl|q
    · exact w y t
    · exact b g q y (d t)

theorem line_nonflat (p : 0<r) (a : AnalyticOnNhd ℝ f (ball o r))
    (k : o+v∈ball o r) (u : ∀ᶠ t in 𝓝 (0:ℝ),f (o+t • v)=0) : f (o+v)=0 := by
  let c (t : ℝ) := o+t • v
  have ca : ContDiff ℝ ω c := by unfold c;fun_prop
  have s (t : ℝ) (h : t∈Icc (0:ℝ) 1) : c t∈ball o r := by
    have b := convex_ball o r (mem_ball_self p) k (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)
    rwa [sub_smul,one_smul,smul_add,←add_assoc,sub_add_cancel] at b
  have j : AnalyticOnNhd ℝ (f ∘ c) (Icc 0 1) := fun t h =>
    (a (c t) (s t h)).comp ca.contDiffAt.analyticAt
  have y := j.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) u (right_mem_Icc.mpr zero_le_one)
  simpa [c] using y

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

theorem common_direction (i : F.Finite) (w : ∀ f∈F,AnalyticAt ℝ f o) :
    ∃ v : E,∀ f∈F,(∀ᶠ t in 𝓝 (0:ℝ),f (o+t • v)=0) → ∀ᶠ y in 𝓝 o,f y=0 := by
  obtain ⟨r,p,a⟩ := common_ball i w
  obtain ⟨U,k,_,⟨z,j⟩,d⟩ := open_avoid i p a
  refine ⟨z-o,?_⟩
  intro f e t
  have l : o+(z-o)∈ball o r := by rw [add_sub_cancel];exact k j
  exact d f e z j (by simpa using line_nonflat p (a _ e) l t)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

def axis (o : Space (n+1)) (j : Fin (n+1)) (y : Space (n+1)) := y j-o j

theorem axis_smooth (o : Space (n+1)) (j : Fin (n+1)) :
    ContDiff ℝ ω (axis o j) := (contDiff_apply ℝ ℝ j).sub contDiff_const

theorem axis_regular (o : Space (n+1)) (j : Fin (n+1)) :
    ¬∀ᶠ y in 𝓝 o,axis o j y=0 := by
  intro e
  have d : AnalyticOnNhd ℝ (axis o j) univ :=
    fun _ _ => (axis_smooth o j).contDiffAt.analyticAt
  have k := d.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ o) e
    (mem_univ (o+1))
  simp [axis] at k

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {n : ℕ} {o v y : Space (n+1)} {j : Fin (n+1)}
    {F : Set (Space (n+1) → ℝ)} {r : ℝ}

/-- The chosen vertical direction is transverse to every coordinate
hyperplane, including the faces of boxes selected later. -/
theorem transverse (i : F.Finite) (w : ∀ f∈F,AnalyticAt ℝ f o) :
    ∃ v : Space (n+1),(∀ j,v j≠0) ∧
      ∀ f∈F,(∀ᶠ t in 𝓝 (0:ℝ),f (o+t • v)=0) → ∀ᶠ y in 𝓝 o,f y=0 := by
  have k : ∀ f∈F ∪ range (axis o),AnalyticAt ℝ f o := by
    rintro f (t|⟨j,rfl⟩)
    · exact w _ t
    · exact (axis_smooth o j).contDiffAt.analyticAt
  obtain ⟨v,e⟩ := common_direction (i.union (finite_range _)) k
  refine ⟨v,?_,fun f t => e f (.inl t)⟩
  intro j l
  apply axis_regular o j
  apply e _ (.inr (mem_range_self j))
  exact Eventually.of_forall fun t => by simp [axis,l]

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.common_ball
#print axioms ClosedSimilarity.Preparation.open_decide
#print axioms ClosedSimilarity.Preparation.open_avoid
#print axioms ClosedSimilarity.Preparation.line_nonflat
#print axioms ClosedSimilarity.Preparation.common_direction
#print axioms ClosedSimilarity.Preparation.axis_smooth
#print axioms ClosedSimilarity.Preparation.axis_regular
#print axioms ClosedSimilarity.Preparation.transverse
