import SolitonClassification.Mirror.MirrorCriterion

/-! # One polynomial system for curvature, curvature derivative and both supports -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

abbrev QuadState := (ℝ × ℝ) × ℝ × ℝ

def dynamics (a b : ℝ) (z : QuadState) : QuadState :=
  ((z.1.2,-a*z.2.2-b*z.2.1-z.1.1^3/2),(1+z.1.1*z.2.2,-z.1.1*z.2.1))

def Trajectory (a b : ℝ) (f : ℝ → QuadState) :=
  ∀ t, HasDerivAt f (dynamics a b (f t)) t

theorem Trajectory.unique {a b : ℝ} {f g : ℝ → QuadState}
    (p : Trajectory a b f) (q : Trajectory a b g) {x : ℝ} (e : f x=g x) (y : ℝ) :
    f y=g y := by
  let l := min x y-1
  let r := max x y+1
  have h : x∈Ioo l r := ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  have k : y∈Icc l r := ⟨(sub_le_self _ zero_le_one).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
  have u : Continuous f := continuous_iff_continuousAt.mpr fun t => (p t).continuousAt
  have v : Continuous g := continuous_iff_continuousAt.mpr fun t => (q t).continuousAt
  have m : IsCompact (f '' Icc l r ∪ g '' Icc l r) :=
    (isCompact_Icc.image u).union (isCompact_Icc.image v)
  obtain ⟨R,bound⟩ := m.isBounded.subset_closedBall 0
  have d : ContDiff ℝ 1 (dynamics a b) := by unfold dynamics;fun_prop
  obtain ⟨K,w⟩ := d.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:QuadState) R) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v:=fun _ => dynamics a b)
    (s:=fun _ => Metric.closedBall (0:QuadState) R) (fun _ _ => w) h
    u.continuousOn (fun t _ => p t) (fun t i => bound (.inl ⟨t,Ioo_subset_Icc_self i,rfl⟩))
    v.continuousOn (fun t _ => q t) (fun t i => bound (.inr ⟨t,Ioo_subset_Icc_self i,rfl⟩))
    e k

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Trajectory.unique
