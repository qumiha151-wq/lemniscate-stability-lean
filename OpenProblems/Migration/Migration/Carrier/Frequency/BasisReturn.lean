import Migration.Carrier.Frequency.CompleteJacobi

/-! # Inverse identities for Banach-valued coefficients via an absolutely summable double series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {I J E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {w : I → ℝ} {v : J → ℝ} {C : ℝ}
  {b : HilbertBasis I ℂ H} {c : HilbertBasis J ℂ H} {x : I → E}

theorem round_trip
    (t : Transfer w v (fun i j => ‖inner ℂ (c j) (b i)‖) C)
    (s : Summable (fun i => w i*‖x i‖)) (k : I) :
    (∑' j, inner ℂ (b k) (c j) • ∑' i, inner ℂ (c j) (b i) • x i) = x k := by
  let A i j := inner ℂ (c j) (b i)
  let B j := inner ℂ (b k) (c j)
  have bd (j) : ‖B j‖ ≤ v j := by
    apply (norm_inner_le_norm ..).trans
    rw [b.orthonormal.norm_eq_one,c.orthonormal.norm_eq_one,mul_one]
    exact t.one j
  let g (i) (j) := B j • A i j • x i
  have d : Summable (Function.uncurry g) := by
    apply Summable.of_norm_bounded (t.absolute (fun _ => norm_nonneg _) s).1
    intro p
    change ‖B p.2 • A p.1 p.2 • x p.1‖ ≤ _
    rw [norm_smul,norm_smul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _))
      (norm_nonneg _)
  have j := (t.banach (A := A) (fun _ _ => le_rfl) s).1
  have row (i : I) : (∑' m, g i m) = inner ℂ (b k) (b i) • x i := by
    apply HasSum.tsum_eq
    apply ((c.hasSum_inner_mul_inner (b k) (b i)).smul_const (x i)).congr_fun
    intro n
    exact smul_smul (B n) (A i n) (x i)
  calc
    _ = ∑' m, ∑' i, g i m := by
      apply tsum_congr
      intro m
      exact ((j m).hasSum.const_smul (B m)).tsum_eq.symm
    _ = ∑' i, ∑' m, g i m := d.tsum_comm
    _ = ∑' i, inner ℂ (b k) (b i) • x i := tsum_congr row
    _ = _ := by
      rw [tsum_eq_single k]
      · rw [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one,RCLike.ofReal_one,
          one_pow,one_smul]
      intro i e
      rw [b.orthonormal.inner_eq_zero e.symm,zero_smul]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.round_trip
