import Migration.Carrier.Frequency.SymmetricFrame

/-! # A compact injective self-adjoint resolvent for each real fourth-order cell matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {U V : ℤ → ℂ} {n m : ℤ}
namespace Shift
variable (q : Shift U V ξ)

theorem frame (n m : ℤ) : inner ℂ (q.S (q.A (modes n))) (q.A (modes m)) =
    inner ℂ (q.A (modes n)) (q.S (q.A (modes m))) := by
  rw [q.column,q.column,q.basis,q.basis,inner_smul_left,inner_smul_right,
    inner_add_right,inner_add_left,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,q.matrix.column_inner,
    ← inner_conj_symm (colVec U V ξ n) (modes m),q.matrix.column_inner,q.matrix.herm]
  by_cases e : n = m
  · subst m
    rfl
  · rw [modes.orthonormal.inner_eq_zero e]
    ring

theorem symmetric : q.S.toLinearMap.IsSymmetric := symmetric_frame modes q.A q.S q.frame

end Shift

theorem shifted_inverse (a : RegularMatrix U V) (h : |ξ| ≤ 1) :
    ∃ q : Shift U V ξ, IsCompactOperator q.S ∧ Function.Injective q.S ∧
      q.S.toLinearMap.IsSymmetric ∧
      ∀ n, q.S (((q.L + freq ξ n ^ 4:ℝ):ℂ) • modes n + colVec U V ξ n) = modes n := by
  obtain ⟨q⟩ := a.shift h
  refine ⟨q,q.compact,q.injective,q.symmetric,fun n => ?_⟩
  have t := q.column n
  rw [q.basis] at t
  have d : ((q.L + freq ξ n ^ 4:ℝ):ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := q.large
    positivity
  have v : ((q.L+freq ξ n^4:ℝ):ℂ)*(invDiag ξ q.L n : ℂ) = 1 := by
    rw [invDiag,Complex.ofReal_inv,mul_inv_cancel₀ d]
  have j := congrArg (fun x => ((q.L + freq ξ n^4:ℝ):ℂ) • x) t
  rwa [← map_smul,smul_add,smul_smul,smul_smul,v,one_smul,one_smul] at j

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Shift.symmetric
#print axioms MigrationGeometry.Carrier.Frequency.shifted_inverse
