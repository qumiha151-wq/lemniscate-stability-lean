import Migration.Carrier.Evolution.Restore

/-! # The time derivative of the restored curve and its image in the chosen time norm -/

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

theorem restore_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : ℤ → D.I → E} (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x)
    (L : E →L[ℂ] F) (n l : ℤ) :
    L (restore D x n l) = restore D (fun m => L ∘ x m) n l := by
  symm
  apply HasSum.tsum_eq
  apply (L.hasSum (restore_sum D p s n l)).congr_fun
  exact fun i => (map_smul L _ _).symm

theorem restore_evolves (p : |ξ| ≤ 1) {y : ℤ → D.I → Paths a b} {z : ℤ → D.I → E}
    (s : Mixed wt k (eig ∘ D.μ) j y) (t : Mixed wt k (eig ∘ D.μ) j z)
    (h : ∀ n i, Evolves (y n i) (S.into (z n i))) (n l : ℤ) :
    Evolves (restore D y n l) (S.into (restore D z n l)) := by
  apply evolves_sum (fun i => (h n i).smul (cf ξ (D.F i) l)) (restore_sum D p s n l)
  apply (S.into.hasSum (restore_sum D p t n l)).congr_fun
  exact fun i => (map_smul S.into _ _).symm

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_map
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_evolves
