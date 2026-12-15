import Migration.HalfTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {r t J M : ℝ}

theorem zero_estimate (hr : 0 < r) (ht : 0 < t) (short : t ≤ span r)
    (jp : 0 ≤ J) (mp : 0 ≤ M) :
    (32/25*M/eighth (t/2) + 7/5*(27*r^2*J/eighth t^5)*allowance 0 (t/2)) *
      eighth t ≤ 36/25*M + 7/30*J := by
  have pos := eighth_pos ht
  have half := eighth_pos (half_pos ht)
  have ratio := (eighth_ratio ht (le_refl _)).1
  rw [add_mul,(allowance_pair (half_pos ht).le).1]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 32/25*M/eighth (t/2))).trans
    apply le_of_eq
    field_simp
    ring
  · calc
      _ = (7/5*27/2)*(r*eighth t^2)^2*J := by
        conv_lhs => arg 1; arg 2; arg 1; rw [← eighth_pow ht.le]
        field_simp
      _ ≤ (7/5*27/2)*(1/9)^2*J := by
        have le := span_rate hr ht short
        gcongr
      _ = _ := by ring

theorem second_estimate (hr : 0 < r) (ht : 0 < t) (short : t ≤ span r)
    (jp : 0 ≤ J) (mp : 0 ≤ M) :
    (12/25*M/eighth (t/2)^5 + 41/50*(27*r^2*J/eighth t^5)*allowance 2 (t/2)) *
      eighth t^5 ≤ 96/125*M + 41/75*J := by
  have pos := eighth_pos ht
  have half := eighth_pos (half_pos ht)
  have ratio := (eighth_ratio ht (le_refl _)).2
  rw [add_mul,(allowance_pair (half_pos ht).le).2]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 12/25*M/eighth (t/2)^5)).trans
    apply le_of_eq
    field_simp
    ring
  · have le := eighth_le (half_pos ht).le (half_le_self ht.le)
    calc
      _ ≤ 41/50*(27*r^2*J/eighth t^5)*(2*eighth t^4)*eighth t^5 := by gcongr
      _ = (41/50*27*2)*(r*eighth t^2)^2*J := by field_simp
      _ ≤ (41/50*27*2)*(1/9)^2*J := by
        have up := span_rate hr ht short
        gcongr
      _ = _ := by ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.zero_estimate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.second_estimate
