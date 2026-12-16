import Migration.WaveEdgeRegular

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}
def slope := 8*Real.pi+1
theorem slope_pos : 0 < slope := by unfold slope; positivity

namespace Load
variable (l : Load p v K)
include l

theorem DNbound (x : ℝ) : |DN p v x| ≤ slope*K*‖p.G x‖ := by
  have sg := sin_bound l.toAxes x
  have sl := Real.abs_sin_le_one x
  have cl := Real.abs_cos_le_one x
  have dp := p.pos
  have ng := norm_nonneg (p.G x)
  have mg : p.M x ≤ ‖p.G x‖ := by
    rw [normM,pow_two]; exact mul_le_of_le_one_left ng (l.upper x)
  have s : |2 * Real.sin x^2| ≤ 2*‖p.G x‖ := by
    rw [pow_two,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left ((strip sl).trans sg) (by norm_num)
  have c : |2 * p.δ * Real.cos x^2| ≤ 2*‖p.G x‖ := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*p.δ),pow_two (Real.cos x)]
    exact (mul_le_of_le_one_right (by positivity) ((strip cl).trans cl)).trans
      (mul_le_mul_of_nonneg_left (l.lower x) (by norm_num))
  have t : |2 * p.δ * Real.sin x * Real.cos x| ≤ 2*‖p.G x‖ := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*p.δ)]
    exact (mul_le_of_le_one_right (by positivity) cl).trans
      ((mul_le_of_le_one_right (by positivity) sl).trans
        (mul_le_mul_of_nonneg_left (l.lower x) (by norm_num)))
  have r : |Real.cos x * p.M x| ≤ ‖p.G x‖ :=
    (strip cl).trans ((abs_of_pos (p.positive x)).trans_le mg)
  unfold DN
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  rw [abs_mul _ (J _ _ _),abs_mul _ (H _ _ _),abs_mul _ (Z _ _ _),abs_mul _ (v x).re]
  apply (add_le_add (add_le_add (add_le_add
    (mul_le_mul s (l.Jbound x) (abs_nonneg _) (by positivity))
    (mul_le_mul c (l.Hbound x) (abs_nonneg _) (by positivity)))
    (mul_le_mul t (l.Zbound x) (abs_nonneg _) (by positivity)))
    (mul_le_mul r ((Complex.abs_re_le_norm _).trans (l.bound x)) (abs_nonneg _) ng)).trans
  exact le_of_eq (by unfold slope; ring)

end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.DNbound
