import Migration.Carrier.Macro.ShiftedError

/-! # Convolution of the two absolute envelopes with the frequency shift absorbed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable {M N : ℤ → ℝ} {k : ℕ}

def join (M N : ℤ → ℝ) (l : ℤ) := ∑' n, M (l-n) * N n

theorem join_major (p : Majorant k M) (r : Majorant k N) :
    Majorant k (join M N) ∧ ∀ i j : ℤ,
      HasSum (fun n => M (i-n)*N (n-j)) (join M N (i-j)) := by
  have u : OrderSum wt k N := by
    simpa only [OrderSum,Real.norm_eq_abs,abs_of_nonneg (r.nn _)] using r.sum
  have z := combine_bound p u (fun n t => M n*t)
    (fun n t => by rw [norm_mul,Real.norm_of_nonneg (p.nn n)])
  have v (l : ℤ) : 0 ≤ join M N l :=
    tsum_nonneg fun n => mul_nonneg (p.nn _) (r.nn _)
  refine ⟨⟨v,?_⟩,fun i j => ?_⟩
  · have e : OrderSum wt k (join M N) := z.2.1
    simpa only [OrderSum,Real.norm_eq_abs,abs_of_nonneg (v _)] using e
  have e : HasSum (fun n => M (i-j-n)*N n) (join M N (i-j)) := (z.1 _).hasSum
  apply ((Equiv.subRight j).hasSum_iff.mpr e).congr_fun
  intro n
  rw [Function.comp_apply,Equiv.subRight_apply,sub_sub_sub_cancel_right]

theorem major_shift (p : Majorant (k+2) M) :
    Majorant k (fun n => wt n^2 * M n) := by
  refine ⟨fun i => mul_nonneg (sq_nonneg _) (p.nn i),?_⟩
  simpa only [pow_add,mul_assoc] using p.sum

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.join_major
#print axioms MigrationGeometry.Carrier.Macro.major_shift
