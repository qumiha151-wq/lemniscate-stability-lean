import Migration.Carrier.LongPeriod.PhysicalError

/-! # Weighted convolution with the physical length scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {w B : ℤ → ℝ}

structure Weight (w : ℤ → ℝ) : Prop where
  one : ∀ i, 1 ≤ w i
  add : ∀ i l, w (i+l) ≤ w i * w l

theorem long_weight (N : ℤ) : Weight (weight N) := ⟨weight_one N,weight_add N⟩

theorem wt_weight : Weight wt := ⟨wt_one,wt_add⟩

theorem Weight.nn (u : Weight w) (i : ℤ) : 0 ≤ w i := zero_le_one.trans (u.one i)

theorem Weight.column (u : Weight w) (b : ∀ i, 0 ≤ B i)
    (s : Summable (fun i => w i ^ j * B i)) (m : ℤ) :
    Summable (fun n => w n ^ j * B (n-m)) ∧
    (∑' n, w n ^ j * B (n-m)) ≤ (∑' i, w i^j * B i) * w m ^ j := by
  have z : HasSum (fun n => w (n-m)^j * B (n-m) * w m^j)
      ((∑' i, w i^j * B i) * w m^j) :=
    ((Equiv.subRight m).hasSum_iff.mpr s.hasSum).mul_right _
  have h (n) : w n ^ j * B (n-m) ≤ w (n-m)^j * B (n-m) * w m^j := by
    rw [mul_right_comm _ (B _),← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (u.nn _) (by simpa using u.add (n-m) m) _) (b _)
  have t := z.summable.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_nonneg (u.nn _) _) (b _)) h
  exact ⟨t,hasSum_le h t.hasSum z⟩

theorem Weight.transfer (u : Weight w) (b : ∀ i, 0 ≤ B i)
    (s : Summable (fun i => w i ^ j * B i)) :
    Transfer (fun i => w i ^ j) (fun i => w i ^ j)
      (fun m n => B (n-m)) (∑' i, w i ^ j * B i) :=
  ⟨fun _ _ => b _,fun _ => one_le_pow₀ (u.one _),
    fun i => (u.column b s i).1,fun i => (u.column b s i).2⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.Weight.transfer
#print axioms MigrationGeometry.Carrier.LongPeriod.long_weight
