import SolitonClassification.Limits.ComplexRotation

/-! # The real and complex second-order winding laws for every elliptic support limit -/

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

theorem signed_limit {u : ℕ → ℝ} {L σ : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (h : Ellipse.Signed Y W σ) :
    Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 (σ*angleFrom W 0 L)) := by
  apply a.with_charts e l b
  intro φ i _δ _d _m k
  exact (a.extract i).signed_heading e h (l.comp i.tendsto_atTop) (fun _ => b _)
    (fun n => (k n).live)

theorem rotation_law {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (r : ∀ n, ¬(p n).TwoRoots) :
    ∃ (k : ℕ) (σ : ℝ), 1≤k ∧ Ellipse.Signed Y W σ ∧ angleFrom W 0 L=k*π ∧
      Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 (σ*(k*π))) ∧
      Tendsto (fun n => scaledError (p n) (u n) k) atTop (𝓝 (coefficient (ratio Y))) ∧
      Tendsto (fun n => (p n).marker (u n)) atTop
        (𝓝 (↑(coefficient (ratio Y)*(2*(σ*(k*π))):ℝ)*Complex.I)) := by
  obtain ⟨k,i,m⟩ := a.support_revolutions e l b r
  obtain ⟨σ,s⟩ := e.signed
  have t := a.signed_limit e l b s
  rw [m] at t
  have v := a.angle_error e l b r i m
  refine ⟨k,σ,i,s,m,t,v,complex_scale i ?_ t v⟩
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k*π),
    show |σ|=1 by rcases s.1 with rfl|rfl <;> simp,one_mul]

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.signed_limit
#print axioms ClosedSimilarity.Limits.Convergence.rotation_law
