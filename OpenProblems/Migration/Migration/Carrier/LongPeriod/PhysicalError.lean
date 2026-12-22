import Migration.Carrier.LongPeriod.ShiftError

/-! # Direct comparison with the physical Jacobi operator in the long-period coefficient norm -/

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
variable [NormedSpace ℂ E] [CompleteSpace E]

theorem physical_difference (p : 0 < N) (r : ℤ) (s : Mixed wt k wt j x)
    {t d : ℕ} (v : Mixed wt t wt d (Frozen.jacobi (waveNo N r) ∘ x)) :
    physical N (fold N r x) - fold N r (Frozen.jacobi (waveNo N r) ∘ x) =
      fold N r (error N r x) := by
  rw [physical_eq p r s]
  funext q
  have b := (summand_sum p r q s).hasSum.prod_fiberwise (fun l => summand_fast p r q l s)
  exact (b.summable.hasSum.sub (fold_sum N r v q)).tsum_eq.symm

theorem physical_error (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (s : Mixed wt (j+4) wt (j+3) x) :
    OrderSum (weight N) j (fold N r (error N r x)) ∧
      orderNorm (weight N) j (fold N r (error N r x)) ≤
      (N:ℝ)⁻¹ * (2^j * mom shiftKernel j) * mixedNorm wt (j+4) wt (j+3) x := by
  obtain ⟨a,b⟩ := error_bound p u s
  obtain ⟨h,t⟩ := fold_bound p u a
  exact ⟨h,t.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring))⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.physical_difference
#print axioms MigrationGeometry.Carrier.LongPeriod.physical_error
