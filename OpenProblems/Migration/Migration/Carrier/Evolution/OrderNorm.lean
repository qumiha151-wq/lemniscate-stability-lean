import Migration.Carrier.Evolution.ChannelDerivative

/-! # Elementary bounds for Banach-valued weighted absolute sums -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {I E : Type*} [NormedAddCommGroup E] {w : I → ℝ} {k : ℕ}
  {x y : I → E} {M : ℝ}

theorem norm_nn (p : ∀ i, 0 ≤ w i) (k : ℕ) (x : I → E) :
    0 ≤ orderNorm w k x :=
  tsum_nonneg fun i => mul_nonneg (pow_nonneg (p i) _) (norm_nonneg _)

theorem order_sub (p : ∀ i, 0 ≤ w i) (s : OrderSum w k x) (t : OrderSum w k y) :
    OrderSum w k (x-y) ∧ orderNorm w k (x-y) ≤ orderNorm w k x + orderNorm w k y := by
  have r := s.hasSum.add t.hasSum
  have j (i : I) : w i ^ k * ‖(x-y) i‖ ≤ w i ^ k * ‖x i‖ + w i ^ k * ‖y i‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (pow_nonneg (p i) _)
  have b : OrderSum w k (x-y) :=
    r.summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (p i) _) (norm_nonneg _)) j
  exact ⟨b,hasSum_le j b.hasSum r⟩

theorem order_zero (w : I → ℝ) (k : ℕ) :
    OrderSum w k (0 : I → E) ∧ orderNorm w k (0 : I → E) = 0 := by
  simp [OrderSum,orderNorm]

theorem order_lower (p : ∀ i, 1 ≤ w i) {j : ℕ} (h : j ≤ k) (s : OrderSum w k x) :
    OrderSum w j x ∧ orderNorm w j x ≤ orderNorm w k x := by
  have b (i : I) : w i ^ j * ‖x i‖ ≤ w i ^ k * ‖x i‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (p i) h) (norm_nonneg _)
  have u : OrderSum w j x := s.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (zero_le_one.trans (p i)) _) (norm_nonneg _)) b
  exact ⟨u,u.tsum_le_tsum b s⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.order_sub
#print axioms MigrationGeometry.Carrier.Evolution.order_zero
#print axioms MigrationGeometry.Carrier.Evolution.order_lower
