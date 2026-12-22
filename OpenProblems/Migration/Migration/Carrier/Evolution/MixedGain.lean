import Migration.Carrier.Evolution.MixedFlip

/-! # Sum channel estimates, retaining gains in the outer weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {I J E : Type*} [NormedAddCommGroup E] {u : I → ℝ} {v : J → ℝ}
  {j k : ℕ} {x : I → J → E}
variable {K F : Type*} [NormedAddCommGroup F] {w : K → ℝ}
  {r m : ℕ} {y : I → K → F} {C : ℝ}

theorem Mixed.gain (s : Mixed u j v k x) (p : ∀ i, 0 ≤ u i) (q : ∀ l, 0 ≤ w l)
    (h : ∀ i, OrderSum v k (x i) → OrderSum w m (y i) ∧
      u i ^ r * orderNorm w m (y i) ≤ C * orderNorm v k (x i)) :
    Mixed u (j+r) w m y ∧ mixedNorm u (j+r) w m y ≤ C * mixedNorm u j v k x := by
  have a := s.total.hasSum.mul_left C
  have b (i) : u i ^ (j+r) * orderNorm w m (y i) ≤
      C * (u i ^ j * orderNorm v k (x i)) := by
    rw [pow_add,mul_assoc,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h i (s.row i)).2 (pow_nonneg (p i) _)
  have t := a.summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (p i) _) (norm_nn q _ _)) b
  exact ⟨⟨fun i => (h i (s.row i)).1,t⟩,hasSum_le b t.hasSum a⟩

theorem Mixed.bound (s : Mixed u j v k x) (p : ∀ i, 0 ≤ u i) (q : ∀ l, 0 ≤ w l)
    (h : ∀ i, OrderSum v k (x i) → OrderSum w m (y i) ∧
      orderNorm w m (y i) ≤ C * orderNorm v k (x i)) :
    Mixed u j w m y ∧ mixedNorm u j w m y ≤ C * mixedNorm u j v k x := by
  apply s.gain (r := 0) p q
  intro i e
  simpa only [pow_zero,one_mul] using h i e

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Mixed.gain
#print axioms MigrationGeometry.Carrier.Evolution.Mixed.bound
