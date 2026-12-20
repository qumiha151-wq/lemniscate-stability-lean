import SolitonClassification.Limits.ObservableLimit

/-! # No additional convergence assumption on lifts, charts, or corrected variables -/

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

theorem observed_zero {δ L : ℝ} (d : 0<δ) (m : ∀ n, δ≤(p n).minimumStress)
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n))
    (r : ∀ n, ∃ j : ℤ, (p n).totalTurn (u n)=j*π) :
    (∫ t in (0:ℝ)..L, (observed Y W).density t)=0 := by
  obtain ⟨R,w⟩ := Exponential.Circuit.high_chart d
  have v (n : ℕ) : δ≤(p n).circuit.minimumStress := by
    rw [(p n).circuit_min];exact m n
  have h : Tendsto (fun n => (p n).circuit.H) atTop atTop :=
    a.high.congr fun n => (p n).mark.symm
  obtain ⟨φ,i,k⟩ := extraction_of_frequently_atTop
    (h.eventually (eventually_ge_atTop R)).frequently
  let g (n : ℕ) := Classical.choice (w _ (k n) (v _))
  apply Physical.limit_zero (P:=fun n => (p (φ n)).circuit) g d
    (fun _ => v _) (h.comp i.tendsto_atTop) (l.comp i.tendsto_atTop)
    (fun _ => Profile.circuit_lap _ (b _)) _ ((a.extract i).approach e g)
  intro n
  rw [Function.comp_apply,(p (φ n)).circuit_turn (b _)]
  exact r _

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.observed_zero
