import Migration.Carrier.Evolution.CellSolution

/-! # The two right-hand sides in the frozen-frequency equation (10.8) -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a b : ℝ} {S : Scale a b E}
variable [CompleteSpace E]
variable {A B d σ δ : ℝ} {c : ℝ × ℝ → ℝ} {M : ℤ → ℝ}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {ρ : ℝ} {f : ℤ → ℤ → E}

theorem separated (p : |ξ| ≤ 1) (a : 0 < ‖Frequency.phase ξ - 1‖)
    (s : Mixed wt k wt j f) :
    Equation h g T ξ f (solution D h g S f) (derivative D h g S f) := by
  have t := solves D h g T p a (Or.inl le_rfl) s
  rw [project_eq D p a le_rfl s] at t
  exact t

theorem periodic (D : JacobiBasis 0) (s : Mixed wt k wt j f) :
    Equation h g T 0 (fun n => project0 D (f n)) (solution D h g S f) (derivative D h g S f) :=
  solves D h g T (by simp) zero_lt_one (Or.inr rfl) s

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.separated
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.periodic
