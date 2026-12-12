import LengthGrowth.ActualFlow.EndActual
import LengthGrowth.ActualFlow.RotatingPhysical

/-! The additive shift of physical time is negligible even at logarithmic
accuracy in the normalized length. -/

noncomputable section
open Filter Topology FreeElasticScalar
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem sqrt_increment {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ y-x := by
  have h := Real.sqrt_le_sqrt hy
  have p : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hp := zero_le_one.trans hx
  nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt (hp.trans hy),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt y + Real.sqrt x - 1 by linarith)]

theorem arc_root_bound {t : ℝ} (ht : 0 < t) :
    0 ≤ fourthRoot (1+2*t) / fourthRoot t - fourthRoot 2 ∧
    fourthRoot (1+2*t) / fourthRoot t - fourthRoot 2 ≤ 1/t := by
  have eq : (1+2*t)/t = 2+1/t := by field_simp; ring
  have hx : (2:ℝ) ≤ 2+1/t := le_add_of_nonneg_right (by positivity)
  have hp : 1 ≤ Real.sqrt 2 := by simp
  unfold fourthRoot
  rw [← Real.sqrt_div (Real.sqrt_nonneg _),← Real.sqrt_div (by positivity),eq]
  exact ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)),
    (sqrt_increment hp (Real.sqrt_le_sqrt hx)).trans
      ((sqrt_increment (by norm_num) hx).trans_eq (by ring))⟩

theorem arc_root_error :
    Tendsto (fun t : ℝ => (fourthRoot (1+2*t) / fourthRoot t -
      fourthRoot 2) * Real.log t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact mul_nonneg (arc_root_bound (zero_lt_one.trans_le ht)).1 (Real.log_nonneg ht)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact (mul_le_mul_of_nonneg_right (arc_root_bound (zero_lt_one.trans_le ht)).2
      (Real.log_nonneg ht)).trans_eq (by ring)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_root_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_root_error
