import Migration.Carrier.Macro.ClassicalAdjoint

/-! # A frequency index with the two diffusion directions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

abbrev Slot := Bool × ℤ

def size (i : Slot) := wt i.2

theorem size_pos (i : Slot) : 0 < size i := wt_pos _
theorem size_one (i : Slot) : 1 ≤ size i := wt_one _

theorem slots_forward (i j : Slot) : size i ≤ wt (i.2-j.2)*size j := by
  simpa [size] using wt_add (i.2-j.2) j.2

theorem slots_back (i j : Slot) : size j ≤ wt (i.2-j.2)*size i := by
  have h := slots_forward j i
  rw [← neg_sub i.2 j.2,wt_neg] at h
  exact h

theorem slot_weight {M : ℤ → ℝ} {k : ℕ} (s : Majorant k M) (j : Slot) :
    HasSum (fun i : Slot => wt (i.2-j.2)^k * M (i.2-j.2)) (2*mom M k) := by
  let f := fun i : Slot => wt (i.2-j.2)^k * M (i.2-j.2)
  have w (e : Bool) : HasSum (fun m => f (e,m)) (mom M k) :=
    (Equiv.subRight j.2).hasSum_iff.mpr s.sum.hasSum
  have u : Summable f := (summable_prod_of_nonneg
    (show 0 ≤ f from fun i => mul_nonneg (pow_nonneg (wt_pos _).le _) (s.nn _))).mpr
    ⟨fun e => (w e).summable,(hasSum_fintype _).summable⟩
  convert u.hasSum using 1
  rw [u.tsum_prod,tsum_bool,(w false).tsum_eq,two_mul]

theorem size_sum : Summable (fun i : Slot => 1/size i^2) :=
  (summable_prod_of_nonneg (fun i => kernel_nn i.2)).mpr
    ⟨fun _ => kernel_sum,(hasSum_fintype _).summable⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.slot_weight
#print axioms MigrationGeometry.Carrier.Macro.size_sum
