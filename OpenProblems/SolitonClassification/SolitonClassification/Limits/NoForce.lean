import SolitonClassification.Limits.StressDetection
import SolitonClassification.Limits.Accumulated

/-! # Normal velocity vanishes on each open zero-stress interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem stress_uniform {I : Set ℝ} (k : IsCompact I) :
    TendstoUniformlyOn (fun n => (p n).slow.W) W atTop I := by
  refine uniform_from_subsequences k (Profile.trace a).wc (fun u hu => ?_)
  exact ⟨id,tendsto_id,fun t _ => (a.reindex hu).stress t⟩

theorem no_force (h : ∀ᶠ y in 𝓝 x, W y=0) :
    Tendsto (fun q => (p q.1).slow.F q.2) (focus x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro θ ht
  obtain ⟨r,l,z⟩ := Metric.eventually_nhds_iff_ball.mp h
  have j : 0<r/3 := by positivity
  obtain ⟨δ,d,B,f⟩ := detect_stress ht j
  have u := Metric.tendstoUniformlyOn_iff.mp
    (a.stress_uniform (isCompact_closedBall x (r/3+r/3))) δ d
  have v : ∀ᶠ q in focus x,
      (B ≤ (p q.1).slow.h ∧ ∀ y ∈ Metric.closedBall x (r/3+r/3),
        dist (W y) ((p q.1).slow.W y) < δ) ∧ q.2 ∈ Metric.ball x (r/3) :=
    (tendsto_fst.eventually ((a.fast.eventually_ge_atTop B).and u)).and
      (tendsto_snd.eventually (Metric.ball_mem_nhds x j))
  filter_upwards [v] with q hq
  rw [Real.dist_eq,sub_zero]
  by_contra! k
  obtain ⟨y,hy,gy⟩ := f _ _ hq.1.1 k
  rw [←Real.dist_eq] at hy
  have i : dist y x ≤ r/3+r/3 := (dist_triangle y q.2 x).trans
    (add_le_add hy (Metric.mem_ball.mp hq.2).le)
  have t := hq.1.2 y (Metric.mem_closedBall.mpr i)
  rw [z y (Metric.mem_ball.mpr (by linarith)),dist_zero_left] at t
  exact gy.not_ge t.le

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.no_force
