import Migration.Carrier.Macro.ShiftedSquare

/-! # The remainder has only one power of the input frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

namespace Law
variable (D : Law a b d)

def gap (i j : Slot) (n : ℤ) : Paths a b :=
  (diffSymbol n ^ 2 + (magnitude j.2:ℂ)) • (D.leading i.1 j.1).coef a b (i.2-n) +
  diffSymbol n • (D.B i.1 j.1).coef a b (i.2-n) +
    (D.C i.1 j.1).coef a b (i.2-n)

theorem gap_eq (i j : Slot) (n : ℤ) :
    D.gap i j n = D.matrix i (j.1,n) +
      (magnitude j.2:ℂ) • (D.leading i.1 j.1).coef a b (i.2-n) := by
  ext t
  simp only [gap,matrix,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem gap_bound (k : ℕ) : ∃ M, Majorant k M ∧ ∀ i j n,
    ‖D.gap i j n‖ ≤ M (i.2-n)*(wt (n-j.2)^2 * size j) := by
  obtain ⟨X,u,x⟩ := four_entries D.leading a b k
  obtain ⟨Y,v,y⟩ := four_entries D.B a b k
  obtain ⟨Z,w,z⟩ := four_entries D.C a b k
  refine ⟨_,add_major (add_major (u.scale (show (0:ℝ) ≤ 2 by norm_num)) v) w,
    fun i j n => ?_⟩
  have e := one_le_pow₀ (wt_one (n-j.2)) (n:=2)
  have b : 1 ≤ wt (n-j.2)^2 * size j := one_le_mul_of_one_le_of_one_le e (size_one j)
  rw [gap,add_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
  · rw [norm_smul,norm_smul,mul_comm ‖diffSymbol n‖,
      mul_comm ‖diffSymbol n ^ 2 + _‖,mul_comm 2 (X _),mul_assoc (X _) 2]
    apply add_le_add
    · rw [← mul_assoc 2 (wt _^2)]
      exact mul_le_mul (x _ _ _) (mag_change _ _) (norm_nonneg _) (u.nn _)
    apply mul_le_mul (y _ _ _) _ (norm_nonneg _) (v.nn _)
    exact (diff_bound n).trans ((slots_forward (i.1,n) j).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (wt_one _) (by decide)) (size_pos j).le))
  exact (z _ _ _).trans (le_mul_of_one_le_right (w.nn _) b)

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.gap_bound
