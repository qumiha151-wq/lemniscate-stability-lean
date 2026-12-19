import SolitonClassification.Limits.Oval

/-! # Uniqueness for the oscillator with any continuous clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits


open ClosedSimilarity.BernoulliGeometry


def field (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.2.2*p.1,-2*p.2.1^3*p.1)

theorem clock_unique {a b x : ℝ} {r : ℝ → ℝ} {p q : ℝ → ℝ × ℝ}
    (hx : x ∈ Ioo a b) (hr : ContinuousOn r (Icc a b))
    (hp : ∀ s ∈ Icc a b, HasDerivAt p (field (r s,p s)) s)
    (hq : ∀ s ∈ Icc a b, HasDerivAt q (field (r s,q s)) s)
    (he : p x=q x) : EqOn p q (Icc a b) := by
  have pc : ContinuousOn p (Icc a b) := fun s h => (hp s h).continuousAt.continuousWithinAt
  have qc : ContinuousOn q (Icc a b) := fun s h => (hq s h).continuousAt.continuousWithinAt
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr.prodMk pc)
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr.prodMk qc)
  let S := Metric.closedBall (0 : ℝ × ℝ × ℝ) (max c d)
  have v : ContDiff ℝ 1 field := by unfold field;fun_prop
  obtain ⟨K,hK⟩ := (v.contDiffOn (s:=S)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  let F := fun t (y : ℝ × ℝ) => field (r t,y)
  let A := fun t => {y : ℝ × ℝ | (r t,y)∈S}
  have w : ∀ t ∈ Ioo a b, LipschitzOnWith K (F t) (A t) := by
    intro t _
    refine LipschitzOnWith.of_dist_le_mul fun u h v j => ?_
    have l := hK.dist_le_mul (r t,u) h (r t,v) j
    simpa only [Prod.dist_eq (x:=(r t,u)) (y:=(r t,v)),dist_self,
      max_eq_right dist_nonneg] using l
  refine ODE_solution_unique_of_mem_Icc w hx pc (fun t h => hp t (Ioo_subset_Icc_self h))
    ?_ qc (fun t h => hq t (Ioo_subset_Icc_self h)) ?_ he
  · intro t h
    exact mem_closedBall_zero_iff.mpr
      ((hc t (Ioo_subset_Icc_self h)).trans (le_max_left ..))
  · intro t h
    exact mem_closedBall_zero_iff.mpr
      ((hd t (Ioo_subset_Icc_self h)).trans (le_max_right ..))

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.clock_unique
