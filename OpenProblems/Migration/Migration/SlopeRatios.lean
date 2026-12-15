import Migration.SlopeTable

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem rational_row {q d n z : ℕ} (zp : 0 < z)
    (aa : 4*4096 ≤ q) (bb : q ≤ 300*4096)
    (cc : 4*1005*d*q^4 ≤ 1000*(2*z)*4096^4)
    (dd : 195*5*n*10^13*(2*z)*4096^4 ≤ 4*2^160*d*q^4) :
    let r := (q:ℝ)/4096
    let h := (d:ℝ)/(2*z)
    4 ≤ r ∧ r ≤ 300 ∧ 1005/1000*h*r^4 ≤ 1/4 ∧
    195*(5/4)*((n:ℝ)/2^160)*10^13 ≤ h*r^4 := by
  have pos : 0 < (z:ℝ) := by exact_mod_cast zp
  have c : (4:ℝ)*1005*d*(q:ℝ)^4 ≤ 1000*(2*(z:ℝ))*4096^4 := by exact_mod_cast cc
  have e : (195:ℝ)*5*n*10^13*(2*(z:ℝ))*4096^4 ≤ 4*2^160*(d:ℝ)*(q:ℝ)^4 := by
    exact_mod_cast dd
  refine ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast aa),
    (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast bb),?_,?_⟩
  · field_simp
    linarith only [c]
  · field_simp
    linarith only [e]

theorem row_bounds (i : ℕ) (hi : i < 454) :
    let r := LabelRate.root i
    let h := LabelRate.h i
    4 ≤ r ∧ r ≤ 300 ∧ 1005/1000*h*r^4 ≤ 1/4 ∧
      195*(5/4)*load i*10^13 ≤ h*r^4 := by
  have ok := checked_row i hi
  unfold rowTest at ok
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ok
  rw [LabelRate.root_ticks]
  exact rational_row LabelRate.scale_pos a b c d

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.row_bounds
