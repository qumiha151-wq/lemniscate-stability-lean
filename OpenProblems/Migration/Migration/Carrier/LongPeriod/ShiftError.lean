import Migration.Carrier.LongPeriod.VariableShift

/-! # Inverse-period error in double weighted norms for all slow frequencies at once -/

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

def error (N r : ℤ) (x : ℤ → ℤ → E) := moved N r x - (Frozen.jacobi (waveNo N r) ∘ x)

theorem error_bound (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (s : Mixed wt (k+4) wt (j+3) x) :
    Mixed wt k wt j (error N r x) ∧
    mixedNorm wt k wt j (error N r x) ≤
      (N:ℝ)⁻¹ * mom shiftKernel j * mixedNorm wt (k+4) wt (j+3) x := by
  let C := (N:ℝ)⁻¹ * mom shiftKernel j
  have a (m) := shift_bound p u m (s.row m)
  have b (m) : wt m ^ k * orderNorm wt j (error N r x m) ≤
      C * (wt m ^ (k+4) * orderNorm wt (j+3) (x m)) := by
    apply (mul_le_mul_of_nonneg_left (a m).2 (pow_pos (wt_pos m) k).le).trans_eq
    unfold C
    ring
  have l := s.total.hasSum.mul_left C
  have t := l.summable.of_nonneg_of_le (fun m => mul_nonneg (pow_pos (wt_pos m) _).le
    (norm_nn (fun t => (wt_pos t).le) _ _)) b
  exact ⟨⟨fun m => (a m).1,t⟩,hasSum_le b t.hasSum l⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.error_bound
