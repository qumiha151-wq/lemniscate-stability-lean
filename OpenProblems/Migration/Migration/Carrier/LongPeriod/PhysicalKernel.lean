import Migration.Carrier.LongPeriod.SeriesControl

/-! # One rapidly decreasing majorant for all physical Jacobi rows -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}

def stencil (t : ℤ) := atom t + major (cf 0 jacU) (cf 0 jacV) t

theorem stencil_rapid : Rapid stencil := by
  have m := major_rapid jacU_smooth.fast jacV_smooth.fast
  refine ⟨fun t => add_nonneg (atom_rapid.nn t) (m.nn _),fun j => ?_⟩
  simpa only [stencil,mul_add] using (atom_rapid.summable j).add (m.summable j)

theorem row_origin (z : ℝ) (t : ℤ) :
    ‖row z t‖ ≤ |z|^4 * atom t +
      (‖cf 0 jacU t‖ + |z| * |z-t| * ‖cf 0 jacV t‖) := by
  rw [row_explicit]
  apply (norm_add_le ..).trans
  apply add_le_add
  · by_cases b : t = 0 <;> simp [b,atom,norm_pow]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [show (z:ℂ)-t = ((z-(t:ℝ):ℝ):ℂ) by push_cast; rfl,Complex.norm_real,
    Real.norm_eq_abs]

theorem row_size (z : ℝ) (t : ℤ) :
    ‖row z t‖ ≤ stencil t * (1+|z-t|)^4 := by
  let w := 1 + |z-t|
  have u : 1 ≤ w := le_add_of_nonneg_right (abs_nonneg _)
  have b : |z| ≤ wt t * w := by
    have h := abs_add_le (t:ℝ) (z-t)
    rw [add_sub_cancel] at h
    unfold wt w
    nlinarith only [h,mul_nonneg (abs_nonneg (t:ℝ)) (abs_nonneg (z-t))]
  apply (row_origin z t).trans
  rw [stencil,major,add_mul,add_mul]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · by_cases q : t = 0
    · simp only [q,atom,if_pos,Int.cast_zero,sub_zero,mul_one,one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _
    simp [atom,q]
  · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ u)
  have v : |z| * |z-t| ≤ wt t * w^4 := by
    apply (mul_le_mul b (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
      (mul_nonneg (wt_pos _).le (zero_le_one.trans u))).trans
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (by norm_num)) (wt_pos _).le
  rw [mul_right_comm (wt t)]
  exact mul_le_mul_of_nonneg_right v (norm_nonneg _)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.row_size
#print axioms MigrationGeometry.Carrier.LongPeriod.stencil_rapid
