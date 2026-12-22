import Migration.Carrier.LongPeriod.ResidueProjection

/-! # Assemble a finite family using its total input budget -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}
variable {I : Type*} [Fintype I] {w : ℤ → ℝ}

theorem order_finite (p : ∀ n, 0 ≤ w n) {x : I → ℤ → E}
    (s : ∀ i, OrderSum w j (x i)) :
    OrderSum w j (∑ i, x i) ∧
      orderNorm w j (∑ i, x i) ≤ ∑ i, orderNorm w j (x i) := by
  have v := hasSum_sum (s := Finset.univ) (fun i _ => (s i).hasSum)
  have b (n) : w n ^ j * ‖(∑ i, x i) n‖ ≤ ∑ i, w n ^ j * ‖x i n‖ := by
    rw [Finset.sum_apply,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg (p n) _)
  have t := v.summable.of_nonneg_of_le (fun n =>
    mul_nonneg (pow_nonneg (p n) _) (norm_nonneg _)) b
  exact ⟨t,hasSum_le b t.hasSum v⟩

theorem order_finite_le (p : ∀ n, 0 ≤ w n) {x : I → ℤ → E}
    (s : ∀ i, OrderSum w j (x i)) {B : I → ℝ}
    (v : ∀ i, orderNorm w j (x i) ≤ B i) :
    OrderSum w j (∑ i, x i) ∧ orderNorm w j (∑ i, x i) ≤ ∑ i, B i :=
  ⟨(order_finite p s).1,(order_finite p s).2.trans (Finset.sum_le_sum fun i _ => v i)⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.order_finite
#print axioms MigrationGeometry.Carrier.LongPeriod.order_finite_le
