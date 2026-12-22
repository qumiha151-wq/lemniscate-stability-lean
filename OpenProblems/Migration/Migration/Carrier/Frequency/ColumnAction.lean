import Migration.Carrier.Frequency.CompactColumns

/-! # The series of rank-one operators has exactly the specified columns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {b : HilbertBasis ℤ ℂ E} {v : ℤ → E} {c : ℤ → ℝ}
open InnerProductSpace

theorem columns_apply (b : HilbertBasis ℤ ℂ E) (s : Summable (fun n => ‖v n‖)) (x : E) :
    HasSum (fun n => inner ℂ (b n) x • v n) (columns b v x) := by
  have h := (ContinuousLinearMap.apply ℂ E x).hasSum (column_sum b s).of_norm.hasSum
  simpa only [ContinuousLinearMap.apply_apply,rankOne_apply,columns] using h

theorem column_basis (b : HilbertBasis ℤ ℂ E) (s : Summable (fun n => ‖v n‖)) (n : ℤ) :
    columns b v (b n) = v n := by
  rw [← (columns_apply b s (b n)).tsum_eq,tsum_eq_single n]
  · rw [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one,RCLike.ofReal_one,
      one_pow,one_smul]
  intro m h
  rw [b.orthonormal.inner_eq_zero h,zero_smul]

omit [CompleteSpace E] in
theorem basis_coeff (b : HilbertBasis ℤ ℂ E) {z : ℤ → ℂ} {x : E}
    (h : HasSum (fun n => z n • b n) x) (m : ℤ) : inner ℂ (b m) x = z m := by
  have a : HasSum (fun n => inner ℂ (b m) (z n • b n)) (inner ℂ (b m) x) :=
    (innerSL ℂ (b m)).hasSum h
  rw [← a.tsum_eq,tsum_eq_single m]
  · rw [inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one,
      RCLike.ofReal_one,one_pow,mul_one]
  intro n e
  rw [inner_smul_right,b.orthonormal.inner_eq_zero (Ne.symm e),mul_zero]

omit [CompleteSpace E] in
theorem basis_ext (b : HilbertBasis ℤ ℂ E) {x y : E}
    (a : ∀ n, inner ℂ (b n) x = inner ℂ (b n) y) : x = y := by
  apply b.repr.injective
  ext n
  simp only [b.repr_apply_apply,a]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.columns_apply
#print axioms MigrationGeometry.Carrier.Frequency.column_basis
#print axioms MigrationGeometry.Carrier.Frequency.basis_coeff
#print axioms MigrationGeometry.Carrier.Frequency.basis_ext
