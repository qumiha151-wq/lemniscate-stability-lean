import Migration.Carrier.Frequency.DifferentialRecovery

/-! # Complete smooth classical eigenfunctions for real periodic cell operators with a divergence term -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

structure CellBasis (u v : ℝ → ℂ) (ξ : ℝ) where
  I : Type
  b : HilbertBasis I ℂ CellSpace
  μ : I → ℝ
  F : I → ℝ → ℂ
  potential : SmoothCell u
  multiplier : SmoothCell v
  eigen : ∀ i, CellEigen u v ξ (μ i) (F i)
  smooth : ∀ i, ContDiff ℝ ∞ (F i)
  represents : ∀ i, (eigen i).vec = b i

variable {u v : ℝ → ℂ} {ξ : ℝ}

theorem cell_basis (w : SmoothCell u) (y : SmoothCell v) (a : RealCell u) (j : RealCell v)
    (h : |ξ| ≤ 1) : Nonempty (CellBasis u v ξ) := by
  obtain ⟨ι,b,μ,d⟩ := matrix_basis (regular_of_smooth w y a j) h
  let F := fun i => series ξ (coord (b i))
  have e (i) : CellEigen u v ξ (μ i) (F i) := row_to_eigen (d i).2 h w y (d i).1
  refine ⟨ι,b,μ,F,w,y,e,fun i => (d i).2.smooth h,?_⟩
  intro i
  apply basis_ext modes
  intro n
  rw [← (e i).coeff]
  exact congrFun ((d i).2.coeff ξ) n

namespace CellBasis
variable (B : CellBasis u v ξ)

theorem system : CellOrtho u v ξ B.μ B.F := by
  refine ⟨B.potential,B.multiplier,B.eigen,?_⟩
  simp only [B.represents]
  exact B.b.orthonormal

theorem mode (i : B.I) (n : ℤ) : cf ξ (B.F i) n = inner ℂ (modes n) (B.b i) := by
  rw [(B.eigen i).coeff,B.represents]

theorem nonzero (i : B.I) : B.F i ≠ 0 := by
  intro h
  have a : B.b i = 0 := by
    apply basis_ext modes
    intro n
    rw [← B.mode,h]
    simp [cf,avg]
  exact B.b.orthonormal.ne_zero i a
end CellBasis

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.cell_basis
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.system
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.mode
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.nonzero
