import SolitonClassification.Limits.EccentricMultiplier

/-! # Phase coordinates and positive lower stress follow along every elliptic return limit -/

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

theorem with_charts {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) {E : Type} {x : ℕ → E} {G : Filter E}
    (t : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ δ : ℝ, 0<δ →
      (∀ n, δ≤(p (φ n)).minimumStress) → (∀ n, (p (φ n)).slow.Chart) →
      Tendsto (x ∘ φ) atTop G) : Tendsto x atTop G := by
  have d := sq_pos_of_pos e.ratio_bounds.1
  have k : 0<ratio Y^2/2 := by positivity
  obtain ⟨R,j⟩ := high_chart k
  have v := ((a.minimum_support_limit e l b).eventually_const_lt (half_lt_self d)).and
    (a.high.eventually (eventually_ge_atTop R))
  apply Response.via_extraction
  intro φ i
  obtain ⟨ψ,h,g⟩ := extraction_of_frequently_atTop (i.tendsto_atTop.eventually v).frequently
  exact ⟨ψ,h,t (φ ∘ ψ) (i.comp h) _ k (fun n => (g n).1.le)
    (fun n => Classical.choice (j _ (g n).2 (g n).1.le))⟩

theorem angle_error {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (r : ∀ n, ¬(p n).TwoRoots)
    {j : ℕ} (z : 1≤j) (y : angleFrom W 0 L=j*π) :
    Tendsto (fun n => scaledError (p n) (u n) j) atTop (𝓝 (coefficient (ratio Y))) := by
  apply a.with_charts e l b
  intro φ i δ d m k
  by_cases c : ratio Y=1
  · exact (a.extract i).circular_error e d m c (l.comp i.tendsto_atTop)
      (fun _ => b _) (fun _ => r _) k z y
  exact (a.extract i).eccentric_error e d m (l.comp i.tendsto_atTop) (fun _ => b _) c k z y

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.with_charts
#print axioms ClosedSimilarity.Limits.Convergence.angle_error
