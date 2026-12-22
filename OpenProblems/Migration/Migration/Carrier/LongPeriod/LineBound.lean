import Migration.Carrier.LongPeriod.FoldingSum

/-! # Bound the physical norm without any support restriction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}

theorem fold_bound (p : 0 < N) (a : |waveNo N r| ≤ 1)
    (s : Mixed wt j wt j x) :
    OrderSum (weight N) j (fold N r x) ∧
    orderNorm (weight N) j (fold N r x) ≤ 2^j * mixedNorm wt j wt j x := by
  let A (t : ℤ × ℤ) := weight N t.1 ^ j * ‖x (slow N r t.1 t.2) t.2‖
  have d (t : ℤ × ℤ) : A t ≤
      2^j * (wt (slow N r t.1 t.2)^j * (wt t.2 ^ j * ‖x (slow N r t.1 t.2) t.2‖)) := by
    have h := fold_weight p a (slow N r t.1 t.2) t.2
    rw [index_slow] at h
    unfold A
    simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (weight_pos _ _).le h j)
      (norm_nonneg (x (slow N r t.1 t.2) t.2))
  have b := ((reindex N r).symm.hasSum_iff.mpr (weighted_sum s)).mul_left ((2:ℝ)^j)
  have t : Summable A := b.summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) d
  have l (q) : weight N q ^ j * ‖fold N r x q‖ ≤ ∑' i, A (q,i) := by
    simp only [A,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((fold_abs N r s).prod_factor q))
      (pow_pos (weight_pos _ _) _).le
  have f : OrderSum (weight N) j (fold N r x) :=
    t.prod.of_nonneg_of_le (fun _ => mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) l
  refine ⟨f,(f.tsum_le_tsum l t.prod).trans ?_⟩
  rw [← t.tsum_prod]
  exact hasSum_le d t.hasSum b

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.fold_bound
