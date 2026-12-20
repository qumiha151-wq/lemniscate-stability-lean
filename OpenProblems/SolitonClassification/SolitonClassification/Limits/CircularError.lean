import SolitonClassification.Limits.PositiveWinding

/-! # A second order angular law for genuine nonsingle supports at a circular limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e

theorem circular_error {u : ℕ → ℝ} {L δ : ℝ} (d : 0<δ) (v : ∀ n, δ≤(p n).minimumStress)
    (c : ratio Y=1) (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (r : ∀ n, ¬(p n).TwoRoots)
    (k : ∀ n, (p n).slow.Chart)
    {j : ℕ} (z : 1≤j) (y : angleFrom W 0 L=j*π) :
    Tendsto (fun n => scaledError (p n) (u n) j) atTop (𝓝 (coefficient (ratio Y))) := by
  obtain ⟨q,h,m⟩ := a.circle_near e c b l
  choose n w using fun t => (p t).runs (b t) (k t)
  have i : Phased.Near (fun t => Phased.path (p t) (k t)) (Phased.circle q) :=
    fun ε z => (m ε z).mono fun t s x => s ((k t).time x)
  obtain ⟨u₀,v₀⟩ := Response.circular_law h a.rate_infinite i
    (fun t => Profile.multiple (w t) (r t))
    (a.period_from_counts e c l w) (Profile.perturbation_limit d v a.high)
    (fun t => (Profile.samples (k t) (w t) q).1)
    (fun t => (Profile.samples (k t) (w t) q).2)
  obtain ⟨σ,s,g⟩ := a.support_heading e l b (fun n => (k n).live)
  have x := tendsto_nhds_unique u₀.abs g.abs
  rw [y,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤j*π),
    show |σ|=1 by rcases s with rfl|rfl <;> simp,one_mul] at x
  have t := (Complex.continuous_im.tendsto _).comp v₀
  rw [Response.multiplier_im h] at t
  rw [c]
  exact oriented_law z x u₀ t

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.circular_error
