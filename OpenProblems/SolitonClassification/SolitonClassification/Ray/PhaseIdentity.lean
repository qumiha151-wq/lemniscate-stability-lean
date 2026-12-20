import SolitonClassification.Ray.ContinuousClock

/-! # An exact oval lift on a compact interval of positive stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem lift_exact (z : Motion) {d b : ℝ} (p : 0 < d) (j : 0 < b)
    (pos : 0 ≤ z.v 0) (h : ∀ t ∈ Icc 0 b, d < z.w t) :
    ∀ t ∈ Icc 0 b, M (liftPhase z d t) = z.m t ∧ V (liftPhase z d t) = z.v t := by
  have k := h 0 ⟨le_rfl,j.le⟩
  obtain ⟨ε,y,l⟩ := Metric.eventually_nhds_iff_ball.mp
    ((z.w_c.tendsto 0).eventually (lt_mem_nhds k))
  have f (t) (i : t ∈ Icc (-ε/2) b) : d < z.w t := by
    rcases le_total 0 t with r | r
    · exact h t ⟨r,i.2⟩
    · apply l
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos r]
      linarith only [y,i.1]
  let A := fun t => (M (liftPhase z d t),V (liftPhase z d t))
  let B := fun t => (z.m t,z.v t)
  have eq := clock_unique (p := A) (q := B)
    (show (0:ℝ) ∈ Ioo (-ε/2) b from ⟨by linarith,j⟩)
    (traffic_cont z p).continuousOn
    (fun t _ => ((M_d _).comp t (lift_d z p t)).prodMk ((V_d _).comp t (lift_d z p t)))
    (by
      intro t i
      rw [traffic_exact (f t i).le]
      exact (z.m_d (p.trans (f _ i))).prodMk (z.v_d (p.trans (f _ i))))
    (by
      have v := upper_branch (z.normalized (p.trans k)) pos
      simp only [A,B,liftPhase,intervalIntegral.integral_same,add_zero,rootAt,max_eq_right k.le]
      exact Prod.ext v.1 v.2)
  intro t i
  exact Prod.mk.inj (eq (show t ∈ Icc (-ε/2) b from ⟨by linarith [i.1],i.2⟩))

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.lift_exact
