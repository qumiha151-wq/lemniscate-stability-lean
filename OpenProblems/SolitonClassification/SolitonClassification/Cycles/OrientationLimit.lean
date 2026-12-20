import SolitonClassification.Cycles.OutlineRange

/-! # The direction at the peak and the signed total turn determine the motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
theorem sign_stabilizes {v : ℕ → ℝ} {c σ : ℝ} (s : Sign σ) (u : 0<c)
    (b : ∀ n, |v n|=c) (y : Tendsto v atTop (𝓝 (σ*c))) :
    ∀ᶠ n in atTop, v n=σ*c := by
  rcases s with rfl|rfl
  · rw [one_mul] at *
    filter_upwards [y.eventually (lt_mem_nhds u)] with n a
    exact (abs_of_pos a).symm.trans (b n)
  rw [neg_one_mul] at *
  filter_upwards [y.eventually (gt_mem_nhds (neg_lt_zero.mpr u))] with n a
  exact neg_eq_iff_eq_neg.mp ((abs_of_neg a).symm.trans (b n))

structure NearOutline (a ε : ℝ) (N : ℕ) (p : Profile) : Prop where
  length : |p.length-totalLength a N|<ε
  fit : ∃ σ, Sign σ ∧ p.rotation=σ*(N*(2*π)) ∧
    (∀ t, dist (standardLap a N t) (fullLap p σ t)<ε) ∧
    Metric.hausdorffDist (range (aligned p σ)) (range (Oval.ellipse a))<ε

theorem lap_limit {p : ℕ → Profile} {Y W : ℝ → ℂ} {L ε : ℝ} {N : ℕ}
    (i : 0<N) (b : ∀ n, |(p n).rotation|=N*(2*π))
    (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (m : EllipseMoments Y W L N) (j : 0<ε) :
    ∀ᶠ n in atTop, NearOutline (ratio Y) ε N (p n) := by
  obtain ⟨σ,h⟩ := e.signed
  have g := a.signed_limit e l (fun n => (p n).lap) h
  simp_rw [full_turn,m.turns] at g
  have f := (global_laps (compact_lap a e l h m) (fun _ => lap_periodic _ _)).2
  have v := _root_.half_pos j
  filter_upwards [sign_stabilizes h.1 (by positivity) b g,
    Metric.tendsto_nhds.mp l _ j,Metric.tendstoUniformly_iff.mp f _ v] with n s k w
  exact ⟨by rwa [totalLength,← m.length,←Real.dist_eq],σ,h.1,s,
    fun t => (w t).trans (half_lt_self j),
    (compare_image e.ratio_bounds.1 (lap_ne i m) v w).trans_lt (half_lt_self j)⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.lap_limit
