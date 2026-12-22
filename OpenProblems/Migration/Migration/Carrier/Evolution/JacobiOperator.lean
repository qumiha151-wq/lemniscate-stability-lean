import Migration.Carrier.Evolution.JacobiExpansion

/-! # Boundedness of the Jacobi matrix on all weighted Fourier data -/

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

omit [CompleteSpace E] in
theorem jacobi_formula (ξ : ℝ) (y : ℤ → E) (l : ℤ) :
    jacobi ξ y l = ((((l:ℝ)+ξ)^4:ℝ):ℂ) • y l +
      ∑' m, (cf 0 jacU m - symbol ξ l * symbol ξ (l-m) * cf 0 jacV m) • y (l-m) := by
  simp only [jacobi,diagonal,freq,(show Even (4:ℕ) from by decide).pow_abs]
  rfl

include D in
theorem jacobi_bound (p : |ξ| ≤ 1) {y : ℤ → E} (s : OrderSum wt (j+4) y) :
    (∀ l, Summable (fun m => term ξ l m • y (l-m))) ∧
    OrderSum wt j (jacobi ξ y) ∧
    orderNorm wt j (jacobi ξ y) ≤
      cellCost jacU jacV j * (2 * cellCost jacU jacV (j+4) * orderNorm wt (j+4) y) := by
  obtain ⟨e,t⟩ := (D.system.analysis p s).2
  obtain ⟨w,b⟩ := spectral_action e
  obtain ⟨a,u⟩ := (D.system.synthesis p w).2
  have r := jacobi_synth D p e
  rw [D.synth_analyze p s] at r
  rw [r]
  refine ⟨fun l => ?_,a,u.trans (mul_le_mul_of_nonneg_left
    (b.trans t) (cost_positive _).le)⟩
  have q := (jacobi_series D p e l).summable
  rwa [D.synth_analyze p s] at q

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_formula
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_bound
