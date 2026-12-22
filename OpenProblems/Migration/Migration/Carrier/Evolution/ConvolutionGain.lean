import Migration.Carrier.Evolution.WeightedConvolution

/-! # A gain and a change of Banach space in the same absolute coefficient estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {k : ℕ} {M : ℤ → ℝ}
variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H] [CompleteSpace H]
  {x : ℤ → E} {C R : ℝ}

def combine (T : ℤ → E → H) (x : ℤ → E) (n : ℤ) := ∑' i, T (n-i) (x i)

theorem combine_bound (p : Majorant k M) (s : OrderSum wt k x) (T : ℤ → E → H)
    (g : ∀ n z, ‖T n z‖ ≤ M n * ‖z‖) :
    (∀ n, Summable (fun i => T (n-i) (x i))) ∧
    OrderSum wt k (combine T x) ∧ orderNorm wt k (combine T x) ≤ mom M k * orderNorm wt k x :=
  p.transfer.apply (fun _ => norm_nonneg _) s (fun i n => T (n-i) (x i))
    (fun _ _ => g _ _)

theorem combine_gain (p : Majorant k M) (u : 0 ≤ C) (r : 0 < R)
    (s : OrderSum wt k x) (T : ℤ → E → H)
    (g : ∀ n z, R * ‖T n z‖ ≤ C * M n * ‖z‖) :
    (∀ n, Summable (fun i => T (n-i) (x i))) ∧
    OrderSum wt k (combine T x) ∧
      R * orderNorm wt k (combine T x) ≤ C * mom M k * orderNorm wt k x := by
  have b (n z) : ‖T n z‖ ≤ C/R*M n*‖z‖ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ r,mul_comm _ R]
    exact g n z
  obtain ⟨v,w,l⟩ := combine_bound (p.scale (div_nonneg u r.le)) s T b
  rw [mom_scale,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ r,mul_comm _ R] at l
  exact ⟨v,w,l⟩

omit [CompleteSpace H] in
theorem order_total (s : OrderSum wt k x) : Summable (fun i => ‖x i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (wt_one n))) s

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.combine_bound
#print axioms MigrationGeometry.Carrier.Evolution.combine_gain
#print axioms MigrationGeometry.Carrier.Evolution.order_total
