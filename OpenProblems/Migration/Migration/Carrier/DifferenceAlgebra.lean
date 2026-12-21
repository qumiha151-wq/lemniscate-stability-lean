import Migration.Carrier.SmoothDifference

/-! # Propagate a smooth difference quotient through all field operations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : E → ℝ} {K : Set E}
variable {F : Type*} [NontriviallyNormedField F] [NormedAlgebra ℝ F] {f g u v : E → F}

theorem Expands.mul (a : Expands e K f g) (b : Expands e K u v) :
    Expands e K (fun p => f p * u p) (fun p => g p * v p) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,j⟩ := b
  refine ⟨fun p => r p * u p + g p * s p,?_⟩
  intro p hp
  obtain ⟨l,d,m,n⟩ := h p hp
  obtain ⟨k,t,w,y⟩ := j p hp
  refine ⟨?_,d.mul t,m.mul w,(n.mul t).add (m.mul y)⟩
  dsimp only
  rw [smul_add,← smul_mul_assoc,← mul_smul_comm,l,k]
  ring

theorem Expands.inv (a : Expands e K f g) (b : ∀ p ∈ K, f p ≠ 0) (c : ∀ p ∈ K, g p ≠ 0) :
    Expands e K (fun p => (f p)⁻¹) (fun p => (g p)⁻¹) := by
  obtain ⟨r,h⟩ := a
  refine ⟨fun p => -(r p * (f p)⁻¹ * (g p)⁻¹),?_⟩
  intro p hp
  obtain ⟨l,d,m,n⟩ := h p hp
  have i := b p hp
  have j := c p hp
  refine ⟨?_,d.inv i,m.inv j,((n.mul (d.inv i)).mul (m.inv j)).neg⟩
  dsimp only
  rw [smul_neg,← smul_mul_assoc,← smul_mul_assoc,← sub_eq_iff_eq_add'.mpr l]
  field_simp
  ring

theorem Expands.div (a : Expands e K f g) (b : Expands e K u v) (d : ∀ p ∈ K, u p ≠ 0)
    (j : ∀ p ∈ K, v p ≠ 0) :
    Expands e K (fun p => f p / u p) (fun p => g p / v p) := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv d j)

theorem Expands.pow (a : Expands e K f g) (k : ℕ) :
    Expands e K (fun p => f p ^ k) (fun p => g p ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact Expands.const _ _ _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul a

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Expands.mul
#print axioms MigrationGeometry.Carrier.Modulation.Expands.inv
#print axioms MigrationGeometry.Carrier.Modulation.Expands.div
#print axioms MigrationGeometry.Carrier.Modulation.Expands.pow
