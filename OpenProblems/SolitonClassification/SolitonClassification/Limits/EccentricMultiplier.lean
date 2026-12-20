import SolitonClassification.Limits.EccentricValue

/-! # The uncentered quotient at a noncircular limit with both generator coefficients allowed -/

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

include a e g

theorem eccentric_multiplier {δ L : ℝ} (d : 0<δ) (m : ∀ n, δ≤(p n).minimumStress)
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 L)) (b : ∀ n, (p n).SupportLap (u n))
    (f : ratio Y≠1) :
    Tendsto (fun n => (p n).marker (u n)) atTop
      (𝓝 ((∫ s in (0:ℝ)..L, (observed Y W).density s)/↑(3*γ*(1-ratio Y^2):ℝ))) := by
  have v (n : ℕ) : δ≤(p n).circuit.minimumStress := by
    rw [(p n).circuit_min];exact m n
  have h : Tendsto (fun n => (p n).circuit.H) atTop atTop :=
    a.high.congr fun n => (p n).mark.symm
  have i := a.approach e g
  have t := Physical.factor_limit g d v h l (fun n => Profile.circuit_lap _ (b n)) i
  have w := Physical.initial_limit g h i
  obtain ⟨σ,s⟩ := e.signed
  rw [e.initial_value s (Profile.trace a)] at w
  refine (Response.recover t w (Complex.ofReal_ne_zero.mpr (e.initial_ne f))).congr fun n => ?_
  rw [Physical.angularFactor,(p n).mark,(p n).circuit_turn (b n)]
  rfl

omit g in
theorem eccentric_error {δ L : ℝ} (d : 0<δ) (m : ∀ n, δ≤(p n).minimumStress)
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 L)) (b : ∀ n, (p n).SupportLap (u n))
    (f : ratio Y≠1) (k : ∀ n, (p n).slow.Chart) {j : ℕ} (z : 1≤j)
    (y : angleFrom W 0 L=j*π) :
    Tendsto (fun n => scaledError (p n) (u n) j) atTop (𝓝 (coefficient (ratio Y))) := by
  obtain ⟨σ,s⟩ := e.signed
  have i := a.eccentric_multiplier e (fun n => (p n).transfer (k n)) d m l b f
  have w := (Complex.continuous_im.tendsto _).comp i
  rw [e.normalized_im s (Profile.trace a) y f] at w
  apply oriented_law z _ (a.signed_heading e s l b (fun n => (k n).live)) w
  rw [y,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤j*π),
    show |σ|=1 by rcases s.1 with rfl|rfl <;> simp,one_mul]

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.eccentric_multiplier
#print axioms ClosedSimilarity.Limits.Convergence.eccentric_error
