import Migration.Carrier.LongPeriod.AbsoluteAssembly

/-! # Separate estimates of shifted terms suffice for a bounded operator on weighted sums -/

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
variable {I : Type*} {w : ℤ → ℝ} {x : I → ℤ → E}

theorem shifted_control (p : Weight w) {F : Type*} [NormedAddCommGroup F] {y : ℤ → F}
    (s : OrderSum w k y) {z : ℤ → E} {c : ℝ} (m : ℤ)
    (d : ∀ n, w n ^ j * ‖z n‖ ≤ c * (w (n-m)^k * ‖y (n-m)‖)) :
    OrderSum w j z ∧ orderNorm w j z ≤ c * orderNorm w k y := by
  have r : HasSum (fun n => c * (w (n-m)^k * ‖y (n-m)‖)) (c * orderNorm w k y) :=
    ((Equiv.subRight m).hasSum_iff.mpr s.hasSum).mul_left _
  have b := r.summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (p.nn _) _) (norm_nonneg _)) d
  exact ⟨b,hasSum_le d b.hasSum r⟩

theorem series_control [CompleteSpace E] (p : Weight w) {B : I → ℝ} (v : Summable B)
    (d : ∀ i, OrderSum w j (x i) ∧ orderNorm w j (x i) ≤ B i) :
    (∀ n, Summable (fun i => x i n)) ∧
    OrderSum w j (fun n => ∑' i, x i n) ∧
    orderNorm w j (fun n => ∑' i, x i n) ≤ ∑' i, B i := by
  have l (i) := (d i).2
  have a := v.of_nonneg_of_le (fun _ => norm_nn p.nn _ _) l
  obtain ⟨s,t,e⟩ := order_series p (fun i => (d i).1) a
  exact ⟨s,t,e.trans (a.tsum_le_tsum l v)⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.series_control
#print axioms MigrationGeometry.Carrier.LongPeriod.shifted_control
