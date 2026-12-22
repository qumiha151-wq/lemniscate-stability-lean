import Migration.Carrier.Evolution.FrozenNorms

/-! # Linearity of both transformations on absolutely summable data -/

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

theorem resolve_linear (p : |ξ| ≤ 1) {v : ℤ → ℤ → E}
    (s : Mixed wt k wt j f) (t : Mixed wt k wt j v) (z : ℂ) :
    resolve D (z • f + v) = z • resolve D f + resolve D v := by
  funext n i
  simp only [resolve,mask,Pi.smul_apply,Pi.add_apply]
  split
  · rw [smul_zero,add_zero]
  have a := ((D.system.analysis p (s.row n)).1 i).hasSum
  have b := ((D.system.analysis p (t.row n)).1 i).hasSum
  apply HasSum.tsum_eq
  apply ((a.const_smul z).add b).congr_fun
  intro l
  rw [Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ z]

theorem restore_linear (p : |ξ| ≤ 1) {x y : ℤ → D.I → E}
    (s : Mixed wt k (eig ∘ D.μ) j x) (t : Mixed wt k (eig ∘ D.μ) j y) (z : ℂ) :
    restore D (z • x + y) = z • restore D x + restore D y := by
  funext n l
  apply HasSum.tsum_eq
  apply (((restore_sum D p s n l).const_smul z).add (restore_sum D p t n l)).congr_fun
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_add,smul_comm (cf ξ (D.F i) l) z]

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_linear
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.resolve_linear
