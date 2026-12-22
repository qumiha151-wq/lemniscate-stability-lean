import Migration.Carrier.Evolution.ProductEntry

/-! # Polynomially weighted absolute sums under an operator-valued convolution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {k : ℕ} {M : ℤ → ℝ}

theorem Majorant.col (p : Majorant k M) (m : ℤ) :
    Summable (fun n => wt n ^ k * M (n-m)) ∧
      (∑' n, wt n ^ k * M (n-m)) ≤ mom M k * wt m ^ k := by
  have w : HasSum (fun n => wt (n-m)^k*M (n-m)*wt m^k) (mom M k * wt m ^ k) :=
    ((Equiv.subRight m).hasSum_iff.mpr p.sum.hasSum).mul_right _
  have b (n) : wt n ^ k * M (n-m) ≤ wt (n-m)^k*M (n-m)*wt m^k := by
    rw [mul_right_comm _ (M _),← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (p.nn _)
    exact pow_le_pow_left₀ (wt_pos _).le (by simpa using wt_add (n-m) m) k
  have d := w.summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (wt_pos n).le _)
    (p.nn (n-m))) b
  exact ⟨d,hasSum_le b d.hasSum w⟩

theorem Majorant.transfer (p : Majorant k M) :
    Transfer (fun m => wt m ^ k) (fun n => wt n ^ k) (fun m n => M (n-m)) (mom M k) :=
  ⟨fun _ _ => p.nn _,fun _ => one_le_pow₀ (wt_one _),fun m => (p.col m).1,fun m => (p.col m).2⟩

theorem Majorant.scale (p : Majorant k M) {L : ℝ} (v : 0 ≤ L) :
    Majorant k (fun n => L * M n) := by
  refine ⟨fun _ => mul_nonneg v (p.nn _),?_⟩
  simp_rw [mul_left_comm (wt _ ^ k) L]
  exact p.sum.mul_left _

theorem mom_scale (L : ℝ) (M : ℤ → ℝ) (k : ℕ) :
    mom (fun n => L * M n) k = L * mom M k := by
  simp only [mom,mul_left_comm (wt _^k) L,tsum_mul_left]

theorem Majorant.nonneg (p : Majorant k M) : 0 ≤ mom M k :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg (wt_pos n).le _) (p.nn _)

theorem Majorant.weaken (p : Majorant k M) : Majorant 0 M :=
  ⟨p.nn,by simpa using p.total⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Majorant.transfer
#print axioms MigrationGeometry.Carrier.Evolution.Majorant.scale
#print axioms MigrationGeometry.Carrier.Evolution.Majorant.weaken
