import Migration.Carrier.Frequency.CellHilbert

/-! # Two-sided weighted estimates for any orthonormal system of classical cell eigenfunctions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ι : Type*} {ξ : ℝ} {μ : ι → ℝ} {F : ι → ℝ → ℂ} {u v : ℝ → ℂ}

def cellKernel (u v : ℝ → ℂ) := major (cf 0 u) (cf 0 v)
def cellArray (ξ : ℝ) (F : ι → ℝ → ℂ) (i : ι) (n : ℤ) := ‖cf ξ (F i) n‖
def cellCost (u v : ℝ → ℂ) (k : ℕ) := factor (cellKernel u v) k * budget

structure CellOrtho (u v : ℝ → ℂ) (ξ : ℝ) (μ : ι → ℝ) (F : ι → ℝ → ℂ) : Prop where
  potential : SmoothCell u
  multiplier : SmoothCell v
  eigen : ∀ i, CellEigen u v ξ (μ i) (F i)
  ortho : Orthonormal ℂ (fun i => (eigen i).vec)

namespace CellOrtho
variable (a : CellOrtho u v ξ μ F)
include a

theorem family : Family (cellKernel u v) ξ μ (cellArray ξ F) :=
  matrix_family a.ortho (fun i => (a.eigen i).coeff) a.potential.fast a.multiplier.fast
    (fun i => (a.eigen i).matrix a.potential a.multiplier)

theorem estimates (h : |ξ| ≤ 1) (k : ℕ) :
    Transfer (fun i => eig (μ i)^k) (fun n => wt n ^ k) (cellArray ξ F) (cellCost u v k) ∧
    Transfer (fun n => wt n ^ k) (fun i => eig (μ i)^k)
      (fun n i => cellArray ξ F i n) (2*cellCost u v k) := by
  unfold cellCost
  rw [← mul_assoc 2]
  exact two_way a.family (major_rapid a.potential.fast a.multiplier.fast) h k

theorem fast (h : |ξ| ≤ 1) (i : ι) : Fast (cf ξ (F i)) :=
  ⟨fun _ => norm_nonneg _,fun k =>
    ((a.family.env i).column (major_rapid a.potential.fast a.multiplier.fast) h k).1⟩

theorem expansion (h : |ξ| ≤ 1) (i : ι) (x : ℝ) :
    HasSum (fun n => cf ξ (F i) n * mode ξ n x) (F i x) :=
  twisted_series (a.eigen i).twist (a.eigen i).cont (a.fast h i).summable_norm.of_norm x

end CellOrtho

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.CellOrtho.family
#print axioms MigrationGeometry.Carrier.Frequency.CellOrtho.estimates
#print axioms MigrationGeometry.Carrier.Frequency.CellOrtho.expansion
