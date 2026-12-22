import Migration.Carrier.Evolution.JacobiRows

/-! # Absolute convergence of the lower-order matrix acting on a spectral expansion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (D : JacobiBasis ξ) {x : D.I → E}

theorem row_absolute (s : OrderSum (eig ∘ D.μ) j x) (l : ℤ) :
    Summable (Function.uncurry (fun i m =>
      (term ξ l m * cf ξ (D.F i) (l-m)) • x i)) := by
  have a : Summable (fun i => ‖x i‖) := by
    simpa [OrderSum] using (order_lower (fun i => eig_one (D.μ i)) (Nat.zero_le j) s).1
  apply Summable.of_norm_bounded
    (a.mul_of_nonneg (term_sum ξ l) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  rintro ⟨i,m⟩
  change ‖(term ξ l m * cf ξ (D.F i) (l-m)) • x i‖ ≤ ‖x i‖ * ‖term ξ l m‖
  rw [norm_smul,norm_mul,mul_comm ‖x i‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (coefficient_le D _ _)) (norm_nonneg _)

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.row_absolute
