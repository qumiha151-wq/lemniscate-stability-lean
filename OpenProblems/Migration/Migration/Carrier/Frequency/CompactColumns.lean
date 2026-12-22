import Migration.Carrier.Frequency.JacobiSystem
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # An absolutely summable family of columns gives a compact operator -/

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

def columns (b : HilbertBasis ℤ ℂ E) (v : ℤ → E) : E →L[ℂ] E :=
  ∑' n, rankOne ℂ (v n) (b n)

omit [CompleteSpace E] in
theorem compact_rank (x y : E) : IsCompactOperator (rankOne ℂ x y) :=
  (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℂ x)).comp_clm (innerSL ℂ y)

theorem compact_sum {G : ℤ → E →L[ℂ] E} (s : Summable G)
    (k : ∀ n, IsCompactOperator (G n)) : IsCompactOperator ⇑(∑' n, G n : E →L[ℂ] E) := by
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto s.hasSum
  apply Filter.Eventually.of_forall
  intro a
  change IsCompactOperator ⇑(∑ n ∈ a, G n : E →L[ℂ] E)
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert n a h ih =>
    rw [Finset.sum_insert h]
    exact (k n).add ih

omit [CompleteSpace E] in
theorem column_sum (b : HilbertBasis ℤ ℂ E)
    (s : Summable (fun n => ‖v n‖)) :
    Summable (fun n => ‖rankOne ℂ (v n) (b n)‖) := by
  simpa only [norm_rankOne,b.orthonormal.norm_eq_one,mul_one] using s

theorem compact_columns (b : HilbertBasis ℤ ℂ E) (s : Summable (fun n => ‖v n‖)) :
    IsCompactOperator (columns b v) :=
  compact_sum (column_sum b s).of_norm (fun _ => compact_rank ..)

omit [CompleteSpace E] in
theorem columns_norm (b : HilbertBasis ℤ ℂ E) (s : Summable (fun n => ‖v n‖)) :
    ‖columns b v‖ ≤ ∑' n, ‖v n‖ := by
  have a := norm_tsum_le_tsum_norm (column_sum b s)
  simpa only [norm_rankOne,b.orthonormal.norm_eq_one,mul_one,columns] using a

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.compact_columns
#print axioms MigrationGeometry.Carrier.Frequency.columns_norm
