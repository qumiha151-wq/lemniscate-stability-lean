import Migration.Carrier.Macro.EntryEstimates

/-! # The residual entries converge even from mass data to continuous paths -/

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
variable (l : a ≤ b)

def summand (i j : Slot) (n : ℤ) : Data a b →L[ℂ] Paths a b :=
  (ContinuousLinearMap.mul ℂ (Paths a b) (D.gap i j n)).comp (D.kernel l j n)

def remainder (i j : Slot) : Data a b →L[ℂ] Paths a b :=
  ∑' n, D.summand l i j n

theorem remainder_envelope (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ i j, ∃ B : ℤ → ℝ, (∀ n, 0 ≤ B n) ∧
      HasSum B (M (i.2-j.2)*size j) ∧
      ∀ n x, ‖D.summand l i j n x‖ ≤ B n * ‖x‖ := by
  obtain ⟨M,s,u⟩ := D.gap_bound k
  obtain ⟨N,t,v⟩ := D.kernel_bounds l (k+2)
  obtain ⟨p,w⟩ := join_major s (major_shift t)
  refine ⟨_,p,fun i j => ⟨_,?_,(w i.2 j.2).mul_right (size j),?_⟩⟩
  · exact fun n => mul_nonneg (mul_nonneg (s.nn _) ((major_shift t).nn _)) (size_pos _).le
  intro n x
  change ‖D.gap i j n * D.kernel l j n x‖ ≤ _
  apply (norm_mul_le ..).trans
  have e := mul_le_mul (u i j n) ((v j n).1.point x)
    (norm_nonneg _) (mul_nonneg (s.nn _) (mul_nonneg (sq_nonneg _) (size_pos _).le))
  exact e.trans_eq (by ring)

theorem remainder_sum (i j : Slot) (x : Data a b) :
    HasSum (fun n => D.gap i j n * D.kernel l j n x) (D.remainder l i j x) := by
  obtain ⟨_,_,y⟩ := D.remainder_envelope l 0
  obtain ⟨B,p,s,u⟩ := y i j
  exact entry_sum (T:=D.summand l i j) p s.summable u x

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.remainder_sum
