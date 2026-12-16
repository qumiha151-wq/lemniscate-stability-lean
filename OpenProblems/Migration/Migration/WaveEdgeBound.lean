import Migration.WaveEdgeNumerator

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def C := 4 * Real.pi + cost

namespace Load
variable {p : Base} {v : ℝ → ℂ} {K : ℝ}
variable (l : Load p v K)
include l

theorem value_ratio (x : ℝ) : |ratio p v x| ≤ |tilt p v|/2/p.M x + cost*K := by
  rw [ratio,abs_div,abs_of_pos (p.positive x)]
  have h := div_le_div_of_nonneg_right (l.bound_N x) (p.positive x).le
  rwa [add_div,mul_div_cancel_right₀ _ (p.positive x).ne'] at h

theorem upper_W (x : ℝ) : ‖W p v x‖ ≤ |tilt p v|/(2*p.δ^2) + C*K := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (l.Bbound x) ((mul_le_of_le_one_right (abs_nonneg _)
    (sizeX l.toAxes x)).trans (l.value_ratio x))).trans
  have h : p.δ^2 ≤ p.M x := by
    rw [normM]; exact pow_le_pow_left₀ p.pos.le (l.lower x) 2
  have k := div_le_div_of_nonneg_left (show 0 ≤ |tilt p v|/2 by positivity)
    (pow_pos p.pos 2) h
  rw [← div_div,C]
  linarith only [k]

theorem shift : |tilt p v|/2/p.δ ≤ |height p v|/(2*p.δ) + (Real.pi/2)*K := by
  rw [← div_div,div_le_iff₀ p.pos,add_mul,div_mul_cancel₀ _ p.pos.ne']
  have t := abs_add_le (height p v) (p.δ * Z p v Real.pi)
  rw [abs_mul,abs_of_pos p.pos] at t
  change |height p v + p.δ * Z p v Real.pi| / 2 ≤ _
  linarith only [t,mul_le_mul_of_nonneg_left (l.Zbound Real.pi) p.pos.le]

theorem upper_U (x : ℝ) : ‖U p v x‖ ≤ |height p v|/(2*p.δ) + (C + Real.pi/2)*K := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (l.Abound x)
    (mul_le_mul_of_nonneg_right (l.value_ratio x) (norm_nonneg _))).trans
  have g := norm_pos_iff.mpr (p.regular x)
  have k := div_le_div_of_nonneg_left (show 0 ≤ |tilt p v|/2 by positivity) p.pos (l.lower x)
  have r : |tilt p v|/2/p.M x * ‖p.G x‖ = |tilt p v|/2/‖p.G x‖ := by
    rw [normM]
    field_simp
  rw [add_mul,r,C]
  linarith only [k,l.shift,mul_le_of_le_one_right (mul_nonneg cost_pos.le l.nonneg) (l.upper x)]

end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.upper_W
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.upper_U
