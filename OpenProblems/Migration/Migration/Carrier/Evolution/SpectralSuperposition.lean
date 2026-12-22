import Migration.Carrier.Evolution.SpectralAction

/-! # Linearity on the double series and four-weight control of the spectral equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ δ : ℝ} {c : ℝ × ℝ → ℝ} {j k : ℕ} {M : ℤ → ℝ}
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : I → ℝ} {x : ℤ → I → E}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ) (S : Scale a b E)

theorem family_linear {y : ℤ → I → E} (s : Mixed wt k (eig ∘ μ) j x)
    (t : Mixed wt k (eig ∘ μ) j y) (z : ℂ) :
    h.traj g S μ (z • x + y) = z • h.traj g S μ x + h.traj g S μ y ∧
    h.speed g S μ (z • x + y) = z • h.speed g S μ x + h.speed g S μ y := by
  have e (i) := h.linear g S (μ i) ((s.flip wt_pos (fun l => eig_pos (μ l))).row i)
    ((t.flip wt_pos (fun l => eig_pos (μ l))).row i) z
  exact ⟨funext fun n => funext fun i => congrFun (e i).1 n,
    funext fun n => funext fun i => congrFun (e i).2 n⟩

variable [CompleteSpace E] {h g}

theorem Family.operator (l : Family h g μ k M)
    (p : 0 < δ) (v : ∀ i, δ ≤ |μ i| ∨ Function.swap x i = 0)
    (s : Mixed wt k (eig ∘ μ) j x) :
    Mixed wt k (eig ∘ μ) j (action μ (h.amplitude g S μ x)) ∧
    mixedNorm wt k (eig ∘ μ) j (action μ (h.amplitude g S μ x)) ≤
      cost4 d δ * mom M k * mixedNorm wt k (eig ∘ μ) j x := by
  obtain ⟨e,t⟩ := l.gain S p v s
  exact ⟨e.act.1,e.act.2.trans t⟩

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.family_linear
#print axioms MigrationGeometry.Carrier.Evolution.Rate.Family.operator
