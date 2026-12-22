import Migration.Carrier.Evolution.SpectralEquation

/-! # Absolute double summability and changes of the slow summation index -/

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

theorem Mixed.absolute (s : Mixed u j v k x) (p : ∀ i, 1 ≤ u i) (q : ∀ l, 1 ≤ v l) :
    Summable (fun t : I × J => ‖x t.1 t.2‖) := by
  have a := (mixed_iff (fun i => zero_lt_one.trans_le (p i))
    (fun l => zero_lt_one.trans_le (q l))).mp s
  apply a.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro t
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (p _)) (one_le_pow₀ (q _)))

theorem shifted_absolute {x : ℤ → I → E} (s : Summable (fun t : ℤ × I => ‖x t.1 t.2‖))
    (n : ℤ) : Summable (fun t : I × ℤ => ‖x (n-t.2) t.1‖) :=
  ((Equiv.prodCongr (Equiv.subLeft n) (Equiv.refl I)).summable_iff.mpr s).prod_symm

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Mixed.absolute
#print axioms MigrationGeometry.Carrier.Evolution.shifted_absolute
