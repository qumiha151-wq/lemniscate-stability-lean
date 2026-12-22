import Migration.Carrier.Evolution.FrozenEquation

/-! # Combined constants for spectral analysis, time response and Fourier synthesis -/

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
  {f : ℤ → ℤ → E}
variable [CompleteSpace E]

def through (j m : ℕ) (C : ℝ) := cellCost jacU jacV m * C * (2 * cellCost jacU jacV j)

theorem through_nn (j m : ℕ) {C : ℝ} (p : 0 ≤ C) : 0 ≤ through j m C :=
  mul_nonneg (mul_nonneg (cost_positive _).le p)
    (mul_nonneg (by norm_num) (cost_positive _).le)

theorem through_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {m : ℕ} {C : ℝ} {z : ℤ → D.I → F} (p : |ξ| ≤ 1) (s : Mixed wt k wt j f)
    (q : 0 ≤ C) (e : Mixed wt k (eig ∘ D.μ) m z ∧
      mixedNorm wt k (eig ∘ D.μ) m z ≤ C * mixedNorm wt k (eig ∘ D.μ) j (resolve D f)) :
    Mixed wt k wt m (restore D z) ∧
    mixedNorm wt k wt m (restore D z) ≤ through j m C * mixedNorm wt k wt j f := by
  obtain ⟨a,u⟩ := restore_bound D p e.1
  refine ⟨a,u.trans ?_⟩
  have d := e.2.trans (mul_le_mul_of_nonneg_left (resolve_bound D p s).2 q)
  simpa only [through,mul_assoc] using mul_le_mul_of_nonneg_left d (cost_positive m).le

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.through_bound
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.through_nn
