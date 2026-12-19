import SolitonClassification.Limits.HalfArc

/-! # Every nonexceptional finite return limit contains a whole central traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem FullTrace.contains_half {Y W : ℝ → ℂ} (a : FullTrace Y W) :
    ∃ s t, HalfArc Y W s t ∧ ∃ x, ‖W x‖=ratio Y^2 := by
  rcases a.ellipse_or_chain with e|c
  · obtain ⟨x,h⟩ := e.2.2.2.2.2.1 π
    exact ⟨0,x,a.toTrace.half_arc e h,e.min_weight⟩
  refine ⟨_,_,c.half_arc,leftEnd W 0,?_⟩
  rw [(c.endpoints c.center).2.2.1,c.zero_ratio,norm_zero];norm_num

theorem Chain.period_width {Y W : ℝ → ℂ} (a : Chain Y W) {L : ℝ}
    (i : 0<L) (s : Function.Periodic (fun t => ‖W t‖) L) :
    halfLength (ratio Y)≤L := by
  rw [a.zero_ratio,flat_lengths.1]
  have v : W (leftEnd W 0+L)=0 := norm_eq_zero.mp
    ((s _).trans (by simp only [(a.endpoints a.center).2.2.1,norm_zero]))
  by_contra! h
  have k : leftEnd W 0+L∈spanAt W 0 := by
    rw [(a.passage a.center).1,a.central_cut.1,a.central_cut.2]
    exact ⟨by linarith,by linarith⟩
  exact (norm_pos_iff.mp (active k)) v

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem width {u : ℕ → ℝ} {L : ℝ}
    (l : Tendsto u atTop (𝓝 L)) (b : ∀ n, (p n).SupportLap (u n))
    (j : ∀ n, ¬(p n).TwoRoots) : halfLength (ratio Y)≤L := by
  rcases (Profile.full_trace a).ellipse_or_chain with e|c
  · obtain ⟨n,i,r⟩ := a.support_revolutions e l b j
    obtain ⟨x,h⟩ := e.2.2.2.2.2.1 π
    rw [←((Profile.trace a).half_arc e h).extent,sub_zero]
    apply e.2.2.2.2.1.le_iff_le.mp
    rw [h,r]
    exact le_mul_of_one_le_left pi_pos.le (by exact_mod_cast i)
  have w (n : ℕ) := (p n).w_period (b n)
  exact c.period_width (a.positive_period c.origin l (fun n => (b n).positive) w)
    (a.scalar_period l w)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.width
