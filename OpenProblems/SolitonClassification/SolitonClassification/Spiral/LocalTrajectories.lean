import SolitonClassification.Ray.RadialStrip
import SolitonClassification.SupportFlowContinuity

/-! # A common tube around a solution for both time directions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open Metric
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → E} {f g : ℝ → E} {T R C t : ℝ} {K : ℝ≥0}

def Solves (V : E → E) (f : ℝ → E) := ∀ t, HasDerivAt f (V (f t)) t

omit [FiniteDimensional ℝ E] in
theorem Solves.cont (u : Solves V f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (u t).continuousAt

omit [FiniteDimensional ℝ E] in
theorem tube_right (h : LipschitzOnWith K V (closedBall 0 (R+1)))
    (a : Solves V f) (b : Solves V g)
    (compact : ∀ t ∈ Icc (0:ℝ) T, ‖f t‖ ≤ R) (small : dist (f 0) (g 0)*exp (K*T) < 1)
    (t : ℝ) (i : t ∈ Icc (0:ℝ) T) :
    dist (f t) (g t) ≤ dist (f 0) (g 0)*exp (K*T) := by
  have init : dist (f 0) (g 0) < 1 := by
    have w : 1 ≤ exp (K*T) := Real.one_le_exp (by exact mul_nonneg K.coe_nonneg (i.1.trans i.2))
    exact (le_mul_of_one_le_right dist_nonneg w).trans_lt small
  have step (s : ℝ) (j : s ∈ Icc (0:ℝ) T)
      (close : ∀ r ∈ Icc (0:ℝ) s, dist (f r) (g r) ≤ 1) :
      dist (f s) (g s) ≤ dist (f 0) (g 0)*exp (K*T) := by
    have q (r : ℝ) (k : r ∈ Ico (0:ℝ) s) := compact r ⟨k.1,k.2.le.trans j.2⟩
    have v := dist_le_of_trajectories_ODE_of_mem (v:=fun _ => V) (s:=fun _ => closedBall 0 (R+1))
      (a:=0) (b:=s) (fun _ _ => h) a.cont.continuousOn
      (fun r _ => (a r).hasDerivWithinAt) (fun r k => mem_closedBall_iff_norm.mpr
        (by rw [sub_zero]; exact (q r k).trans (by linarith))) b.cont.continuousOn
      (fun r _ => (b r).hasDerivWithinAt) (fun r k => by
        rw [mem_closedBall]
        apply (dist_triangle_left _ _ (f r)).trans
        rw [dist_zero_right,add_comm]
        exact add_le_add (q r k) (close r (Ico_subset_Icc_self k))) (le_refl _) s ⟨j.1,le_rfl⟩
    rw [sub_zero] at v
    exact v.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left j.2 K.coe_nonneg)) dist_nonneg)
  have l := Ray.fence (a.cont.dist b.cont).continuousOn init
    (fun r k d => (step r k d).trans_lt small)
  exact step t i (fun r k => (l r ⟨k.1,k.2.trans i.2⟩).le)

end

/-! ## Two-sided estimates and joint continuity at arbitrary limiting data -/

section
open Metric
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → E} {f g : ℝ → E} {T R C t : ℝ} {K : ℝ≥0}

omit [FiniteDimensional ℝ E] in
theorem Solves.flip (d : Solves V f) : Solves (-V) (fun r => f (-r)) := by
  intro t
  apply ((d (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv
  simp

theorem Solves.tube (d : Solves V f) (v : ContDiff ℝ 1 V) (u : 0≤T) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, Solves V g → dist (f 0) (g 0)*C < 1 →
      ∀ t : ℝ, |t| ≤ T → dist (f t) (g t) ≤ dist (f 0) (g 0)*C := by
  obtain ⟨R,r⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn d.cont.continuousOn
  obtain ⟨K,h⟩ := v.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:E) (R+1)) (isCompact_closedBall _ _)
  refine ⟨exp (K*T), exp_pos _,fun g e m t i => ?_⟩
  rcases le_total 0 t with j|j
  · exact tube_right h d e (fun s k => r _ ⟨(neg_nonpos.mpr u).trans k.1,k.2⟩) m
      t ⟨j,(le_abs_self t).trans i⟩
  · have w := tube_right h.neg d.flip e.flip (T:=T)
      (fun s k => r _ ⟨neg_le_neg k.2,(neg_nonpos.mpr k.1).trans u⟩)
      (by simpa using m) (-t) ⟨neg_nonneg.mpr j,(neg_le_abs t).trans i⟩
    simpa only [neg_neg,neg_zero] using w

theorem Solves.unique (a : Solves V f) (b : Solves V g)
    (v : ContDiff ℝ 1 V) (i : f 0=g 0) : f=g := by
  funext t
  obtain ⟨C,_,h⟩ := a.tube v (abs_nonneg t)
  have w := h g b (by simp [i]) t le_rfl
  simpa [i] using w

/-- The domains are allowed to have varying parameters, including degenerate
ones. Only continuity of the initial values at the chosen point is required. -/
theorem Solves.limit {α : Type} {l : Filter α} {G : α → ℝ → E} {r : α → ℝ}
    (a : Solves V f) (v : ContDiff ℝ 1 V) (b : ∀ᶠ j in l, Solves V (G j))
    (i : Tendsto (fun j => G j 0) l (𝓝 (f 0))) (s : Tendsto r l (𝓝 t)) :
    Tendsto (fun j => G j (r j)) l (𝓝 (f t)) := by
  obtain ⟨C,_,h⟩ := a.tube v (show 0 ≤ |t|+1 by positivity)
  have w := ((tendsto_const_nhds (x:=f 0)).dist i).mul_const C
  rw [dist_self,zero_mul] at w
  apply ((a.cont.tendsto _).comp s).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ w
  filter_upwards [b,w.eventually_lt_const zero_lt_one,s.abs.eventually_lt_const
    (show |t| < |t|+1 by linarith)] with j e x y
  exact h _ e x _ y.le

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.tube_right
#print axioms ClosedSimilarity.Limits.Spiral.Solves.tube
#print axioms ClosedSimilarity.Limits.Spiral.Solves.limit
