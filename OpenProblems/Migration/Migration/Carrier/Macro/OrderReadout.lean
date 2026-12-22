import Migration.Carrier.Macro.FreeInverse

/-! # The stored norm equals the physical weighted norm with no loss -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem order_of_raw (p : ℕ) (x : DataSum E) :
    HasSum (fun i => size i^p * ‖raw p i x‖) ‖x‖ := by
  apply (data_size x).congr_fun
  intro i
  rw [raw_get,norm_smul,norm_inv,power_norm,← mul_assoc,
    mul_inv_cancel₀ (pow_pos (size_pos i) p).ne',one_mul]

theorem read_order (p : ℕ) (x : DataSum E) :
    OrderSum size p (fun i => raw p i x) ∧ orderNorm size p (fun i => raw p i x) = ‖x‖ :=
  ⟨(order_of_raw p x).summable,(order_of_raw p x).tsum_eq⟩

theorem read_plain (x : DataSum E) :
    OrderSum size 0 (fun i => get i x) ∧ orderNorm size 0 (fun i => get i x) = ‖x‖ := by
  simpa only [raw_zero] using read_order 0 x

def price (A Q : E →L[ℂ] E) := 1 + ‖A‖*‖Q‖ + ‖Q‖

theorem price_nonneg (A Q : E →L[ℂ] E) : 0 ≤ price A Q := by
  unfold price
  positivity

theorem price_bound (A Q : E →L[ℂ] E) (f : E) :
    ‖f+A (Q f)‖+‖Q f‖ ≤ price A Q*‖f‖ := by
  apply (add_le_add (norm_add_le ..) (Q.le_opNorm _)).trans
  unfold price
  rw [add_mul,add_mul,one_mul,mul_assoc]
  exact add_le_add (add_le_add le_rfl ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg A)))) le_rfl

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.read_order
#print axioms MigrationGeometry.Carrier.Macro.price_bound
