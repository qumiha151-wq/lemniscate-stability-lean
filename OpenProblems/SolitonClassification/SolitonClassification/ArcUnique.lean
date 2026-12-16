import SolitonClassification.ArcLocal

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {f g : ℝ → E} {x y z : E} {s t u : ℝ}

theorem Walk.cont (h : Walk b f s t) : ContinuousOn f (uIcc s t) :=
  fun v hv => (h v hv).continuousAt.continuousWithinAt

theorem Walk.sub (h : Walk b f s t) {p q : ℝ} (hp : p∈uIcc s t) (hq : q∈uIcc s t) :
    Walk b f p q := fun v hv => h v (uIcc_subset_uIcc hp hq hv)

theorem Walk.unique (h : Walk b f s t) (k : Walk b g s t) (e : f s=g s) :
    f t=g t := by
  have compact := (isCompact_uIcc.image_of_continuousOn h.cont).union
    (isCompact_uIcc.image_of_continuousOn k.cont)
  obtain ⟨r,hr⟩ := compact.isBounded.subset_closedBall (0:E)
  have sm : ContDiff ℝ ω (F b) := analytic_F.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨K,lk⟩ := sm.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) r) (isCompact_closedBall _ _)
  have a : ∀ v∈uIcc s t, f v∈closedBall (0:E) r := fun v hv =>
    hr (Or.inl ⟨v,hv,rfl⟩)
  have d : ∀ v∈uIcc s t, g v∈closedBall (0:E) r := fun v hv =>
    hr (Or.inr ⟨v,hv,rfl⟩)
  have ch := h.cont
  have ck := k.cont
  unfold Walk at h k
  rcases le_total s t with l|l
  · rw [uIcc_of_le l] at h k a d ch ck
    exact ODE_solution_unique_of_mem_Icc_right
      (v:=fun _ => F b) (s:=fun _ => closedBall (0:E) r) (fun _ _ => lk)
      ch (fun v hv => (h v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
      (fun v hv => a v (Ico_subset_Icc_self hv))
      ck (fun v hv => (k v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
      (fun v hv => d v (Ico_subset_Icc_self hv)) e (right_mem_Icc.mpr l)
  · rw [uIcc_of_ge l] at h k a d ch ck
    exact ODE_solution_unique_of_mem_Icc_left
      (v:=fun _ => F b) (s:=fun _ => closedBall (0:E) r) (fun _ _ => lk)
      ch (fun v hv => (h v (Ioc_subset_Icc_self hv)).hasDerivWithinAt)
      (fun v hv => a v (Ioc_subset_Icc_self hv))
      ck (fun v hv => (k v (Ioc_subset_Icc_self hv)).hasDerivWithinAt)
      (fun v hv => d v (Ioc_subset_Icc_self hv)) e (left_mem_Icc.mpr l)

theorem Reach.unique (h : Reach b x s y) (d : Reach b x s z) : y=z := by
  obtain ⟨f,a,rfl,h⟩ := h
  obtain ⟨g,c,rfl,d⟩ := d
  exact h.unique d (a.trans c.symm)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.unique
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Reach.unique
