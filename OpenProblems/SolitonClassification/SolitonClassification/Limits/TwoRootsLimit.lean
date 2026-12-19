import SolitonClassification.Limits.ShortSupport

/-! # No extra stress hypothesis is needed in the single-cycle case -/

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

theorem near_circle (j : ∀ n, (p n).TwoRoots) :
    ∃ q : ℝ, q^2=3*γ ∧ Phased.Near (fun n => Phased.state (p n)) (Phased.circle q) := by
  obtain ⟨u,b,l,m⟩ := two_collapse a.high j
  have v (t : ℝ) : 1≤‖W t‖ :=
    le_of_tendsto_of_tendsto m (a.value t).norm (Eventually.of_forall fun n => by
      obtain ⟨_,_,_,k⟩ := (p n).least_stress
      exact k t)
  rcases (Profile.full_trace a).ellipse_or_chain with e|k
  · have c := e.ratio_bounds
    obtain ⟨x,i⟩ := e.min_weight
    have r := v x
    rw [i] at r
    exact a.circle_near e (by nlinarith [c.1,c.2]) b l
  have r := v (leftEnd W 0)
  rw [(k.endpoints k.center).2.2.1,norm_zero] at r
  exact (one_pos.not_ge r).elim

theorem two_charts (j : ∀ n, (p n).TwoRoots) :
    ∀ᶠ n in atTop, Nonempty (p n).slow.Chart := by
  obtain ⟨_,_,_,m⟩ := two_collapse a.high j
  obtain ⟨R,k⟩ := high_chart (by norm_num : (0:ℝ)<1/2)
  filter_upwards [a.high.eventually (eventually_ge_atTop R),
    m.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with n i h
  exact k _ i h.le

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.near_circle
#print axioms ClosedSimilarity.Limits.Convergence.two_charts
