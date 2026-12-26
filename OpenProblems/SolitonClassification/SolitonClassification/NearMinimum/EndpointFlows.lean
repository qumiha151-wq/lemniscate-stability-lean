import SolitonClassification.NearMinimum.SecantWindows

/-! # The straight and frozen endpoint profiles via a common polynomial system -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Metric
namespace Windows
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : E → E} {T t a b C : ℝ} {f : ℝ → E}

structure Solution (V : E → E) (f : ℝ → E) (a b C : ℝ) : Prop where
  bound : ∀ t∈Icc a b, ‖f t‖≤C
  law : ∀ t∈Icc a b, HasDerivAt f (V (f t)) t

omit [FiniteDimensional ℝ E] in
theorem Solution.reverse (g : Solution V f a b C) :
    Solution (-V) (fun s => f (-s)) (-b) (-a) C := by
  have i {s} (k : s∈Icc (-b) (-a)) : -s∈Icc a b := by
    simpa using And.intro (neg_le_neg k.2) (neg_le_neg k.1)
  refine ⟨fun _ k => g.bound _ (i k),?_⟩
  intro s k
  apply ((g.law _ (i k)).scomp s (hasDerivAt_id' s).neg).congr_deriv
  simp

variable {α : Type} {l : Filter α} {G : α → ℝ → E} {r : α → ℝ}

theorem propagate (h : ContDiff ℝ 1 V) (p : ∀ s≥0, HasDerivAt f (V (f s)) s)
    (m : ∀ᶠ j in l, Solution V (G j) 0 T C)
    (k : Tendsto (fun j => G j 0) l (𝓝 (f 0)))
    (s : Tendsto r l (𝓝 t)) (i : ∀ᶠ j in l, r j∈Icc 0 T) (y : 0≤t) :
    Tendsto (fun j => G j (r j)) l (𝓝 (f t)) := by
  have c : ContinuousOn f (Icc 0 T) := fun x j => (p x j.1).continuousAt.continuousWithinAt
  obtain ⟨R,u⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  obtain ⟨K,b⟩ := h.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:E) (max R C)) (isCompact_closedBall _ _)
  have w := (((tendsto_const_nhds (x:=f 0)).dist k).mul_const (exp (K*T)))
  rw [dist_self,zero_mul] at w
  apply ((p t y).continuousAt.tendsto.comp s).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ w
  filter_upwards [i,m] with j e a
  have v := dist_le_of_trajectories_ODE_of_mem (v:=fun _ => V)
    (s:=fun _ => closedBall 0 (max R C)) (fun _ _ => b) c
    (fun x g => (p x g.1).hasDerivWithinAt)
    (fun x g => by simpa using (u x (Ico_subset_Icc_self g)).trans (le_max_left R C))
    (g:=G j) (fun x g => (a.law _ g).continuousAt.continuousWithinAt)
    (fun x g => (a.law x (Ico_subset_Icc_self g)).hasDerivWithinAt)
    (fun x g => by simpa using (a.bound x (Ico_subset_Icc_self g)).trans (le_max_right R C))
    (le_refl _) _ e
  rw [sub_zero] at v
  exact v.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e.2 K.coe_nonneg)) dist_nonneg)

theorem propagate_left (h : ContDiff ℝ 1 V) (p : ∀ s≤0, HasDerivAt f (V (f s)) s)
    (m : ∀ᶠ j in l, Solution V (G j) T 0 C)
    (k : Tendsto (fun j => G j 0) l (𝓝 (f 0)))
    (s : Tendsto r l (𝓝 t)) (i : ∀ᶠ j in l, r j∈Icc T 0) (y : t≤0) :
    Tendsto (fun j => G j (r j)) l (𝓝 (f t)) := by
  have w (x : ℝ) (e : 0≤x) :
      HasDerivAt (fun s => f (-s)) ((-V) (f (-x))) x := by
    apply ((p _ (neg_nonpos.mpr e)).scomp x (hasDerivAt_id' x).neg).congr_deriv
    simp
  have d := propagate (V:= -V) (G:=fun j x => G j (-x)) (C:=C) (T:= -T) h.neg w
    (m.mono fun _ z => by simpa using z.reverse) (by simpa using k) s.neg
    (i.mono fun _ e => ⟨neg_nonneg.mpr e.2,neg_le_neg e.1⟩) (neg_nonneg.mpr y)
  simpa using d

end Windows

end

/-! ## Adjoining the radial clock and both generator parameters -/

section
open Excess Spiral
namespace Passage

namespace Lift
variable {f : Leg} {a b t T σ q B : ℝ} {w : Family} {v : Vector4}

abbrev Space := Vector4 × ℝ × ℝ × ℝ
def system (z : Space) : Space :=
  let x := z.1
  let n := z.2.1
  let a := z.2.2.1
  let b := z.2.2.2
  (![x 1-n*x 0/3,x 2-x 0^3/2-2*n*x 1/3,x 3*x 0-n*x 2-b*n,n*(a-x 3)-x 0*x 2],
    -(4/3)*n^2,0,0)

theorem smooth : ContDiff ℝ 1 system := by
  unfold system
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  fun_prop

def lift (f : Leg) (a b t : ℝ) : Space := (f.state t,ν t,a,b)

theorem law (h : Flow f a b) (i : 0≤t) :
    HasDerivAt (lift f a b) (system (lift f a b t)) t := by
  refine HasDerivAt.prodMk ?_ ((dν i).prodMk ((hasDerivAt_const t a).prodMk
    (hasDerivAt_const t b)))
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact h.dk _ i
  · exact h.dv _ i
  · exact h.dF _ i
  exact h.dG _ i

def path (w : Family) (n : ℕ) := lift (w.f n) (w.a n) (w.b n)

theorem segments (h : Depart w σ q B) :
    ∀ᶠ n in atTop, Windows.Solution system (path w n) 0 (w.duration n) 2 := by
  filter_upwards [h.section_data,h.dilation.abs.eventually_lt_const (by norm_num : |(1:ℝ)| < 2),
    h.rotation.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 2)] with n g l m
  refine ⟨?_,fun _ i => law g.toFlow i.1⟩
  intro x i
  simp only [path,lift,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨Compare.small_state g.small h.small.2 i,by
    rw [abs_of_pos (positive i.1)];linarith only [at_most i.1],l.le,m.le⟩

def axisPath (t : ℝ) : Space := (![0,0,0,axial t],ν t,1,0)

theorem straight (i : 0≤t) : HasDerivAt axisPath (system (axisPath t)) t := by
  refine HasDerivAt.prodMk ?_ ((dν i).prodMk ((hasDerivAt_const t (1:ℝ)).prodMk
    (hasDerivAt_const t (0:ℝ))))
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> simp [axisPath,hasDerivAt_const,daxial i]

def orient (v : Vector4) : Vector4 := ![v 0,v 1,-v 2,v 3]

theorem orient_c : Continuous orient := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [orient] <;> fun_prop

@[simp] theorem orient_jet (f : Leg) (s : ℝ) : orient (f.jet s)=f.state s := by
  simp [orient,Leg.jet,Leg.state]

def frozen (v : Vector4) (t : ℝ) : Space := (orient (ice v t),0,1,0)

theorem frozen_d (v : Vector4) (t : ℝ) :
    HasDerivAt (frozen v) (system (frozen v t)) t := by
  refine HasDerivAt.prodMk ?_ ?_
  · apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · apply (ice_k v t).congr_deriv
      simp [frozen,orient]
    · apply (ice_v v t).congr_deriv
      simp [frozen,orient];ring
    · apply (ice_p v t).neg.congr_deriv
      simp [frozen,orient];ring
    apply (ice_q v t).congr_deriv
    simp [frozen,orient]
  simpa [system,frozen] using ((hasDerivAt_const t (0:ℝ)).prodMk
    ((hasDerivAt_const t (1:ℝ)).prodMk (hasDerivAt_const t (0:ℝ))))

end Lift
end Passage

end

/-! ## The two profiles at a moving but bounded distance from an endpoint -/

section
open Excess Spiral
namespace Passage

namespace Lift
variable {f : Leg} {a b t T σ q B : ℝ} {w : Family} {v : Vector4}

def latePath (w : Family) (n : ℕ) (x : ℝ) := path w n (w.duration n+x)

theorem first (h : Depart w σ q B) :
    Tendsto (fun n => path w n 0) atTop (𝓝 (axisPath 0)) := by
  have z := (orient_c.tendsto _).comp h.at_center
  simp only [Function.comp_def,Family.initial,orient_jet] at z
  have e : orient 0=(![0,0,0,axial 0] : Vector4) := by simp [orient]
  rw [e] at z
  exact z.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (h.dilation.prodMk_nhds h.rotation))

theorem last (h : Depart w σ q B) (k : Tendsto w.terminal atTop (𝓝 v)) :
    Tendsto (fun n => latePath w n 0) atTop (𝓝 (frozen v 0)) := by
  have z := (orient_c.tendsto _).comp k
  simp only [Function.comp_def,Family.terminal,orient_jet] at z
  simp only [latePath,add_zero,frozen,ice,travel_zero]
  exact z.prodMk_nhds ((base_top.comp h.long).inv_tendsto_atTop.prodMk_nhds
    (h.dilation.prodMk_nhds h.rotation))

variable {α : Type} {l : Filter α} {j : α → ℕ} {r : α → ℝ}

theorem center (h : Depart w σ q B) (i : Tendsto j l atTop)
    (s : Tendsto r l (𝓝 t)) (y : 0≤t) (u : ∀ᶠ p in l, 0≤r p) :
    Tendsto (fun p => (w.f (j p)).state (r p)) l (𝓝 (![0,0,0,axial t] : Vector4)) := by
  have m : ∀ᶠ p in l, Windows.Solution system (path w (j p)) 0 (t+1) 2 := by
    filter_upwards [i.eventually (segments h),
      (h.long.comp i).eventually (eventually_ge_atTop (t+1))] with p a b
    exact ⟨fun _ g => a.bound _ ⟨g.1,g.2.trans b⟩,fun _ g => a.law _ ⟨g.1,g.2.trans b⟩⟩
  exact (Windows.propagate smooth (fun _ a => straight a) m ((first h).comp i)
    s ((u.and (s.eventually_lt_const (lt_add_one _))).mono fun _ g => ⟨g.1,g.2.le⟩) y).fst_nhds

theorem exit (h : Depart w σ q B) (k : Tendsto w.terminal atTop (𝓝 v))
    (i : Tendsto j l atTop) (s : Tendsto r l (𝓝 t)) (y : t≤0) (u : ∀ᶠ p in l, r p≤0) :
    Tendsto (fun p => (w.f (j p)).state (w.duration (j p)+r p)) l (𝓝 (orient (ice v t))) := by
  have m : ∀ᶠ p in l, Windows.Solution system (latePath w (j p)) (t-1) 0 2 := by
    filter_upwards [i.eventually (segments h),
      (h.long.comp i).eventually (eventually_ge_atTop (1-t))] with p a b
    change 1-t≤w.duration (j p) at b
    have z {x} (g : x∈Icc (t-1) 0) : w.duration (j p)+x∈Icc 0 (w.duration (j p)) :=
      ⟨by linarith only [b,g.1],by linarith only [g.2]⟩
    refine ⟨fun _ g => a.bound _ (z g),?_⟩
    intro x g
    exact ((a.law _ (z g)).scomp x ((hasDerivAt_id' x).const_add _)).congr_deriv (one_smul _ _)
  exact (Windows.propagate_left smooth (fun x _ => frozen_d v x) m ((last h k).comp i)
    s (((s.eventually_const_lt (sub_one_lt _)).and u).mono fun _ g => ⟨g.1.le,g.2⟩)
    y).fst_nhds

theorem same_exit (h : Depart w σ q B) (g : Inlet q (Excess.flip σ v)) :
    Tendsto w.terminal atTop (𝓝 v) := by
  obtain ⟨z,a,b⟩ := h.at_exit
  have e := a.unique g
  have l : σ≠0 := by intro p;have u := h.sign;simp [p] at u
  have x : z=v := by
    funext k
    have y := congrFun e k
    fin_cases k <;> simpa [Excess.flip,l] using y
  rwa [←x]

end Lift
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.propagate
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.propagate_left
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.smooth
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.segments
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.frozen_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.center
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.exit
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Lift.same_exit
