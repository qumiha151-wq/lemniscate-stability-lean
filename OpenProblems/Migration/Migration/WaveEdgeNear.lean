import Migration.WaveEdgeRegular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {y x z : ℝ}

def End (y : ℝ) := y = 0 ∨ y = Real.pi
theorem near_sine (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |Real.sin x| = Real.sin |x-y| := by
  rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (h.trans (half_le_self Real.pi_pos.le))]
  rcases e with rfl|rfl
  · rw [sub_zero]
  · rw [Real.sin_sub_pi,abs_neg]

theorem distance_to_tip (a : Axes p) (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |x-y| ≤ Real.pi/2*‖p.G x‖ := by
  have t := Real.mul_le_sin (abs_nonneg _) h
  rw [← near_sine e h,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at t
  linarith only [t,mul_le_mul_of_nonneg_right (sin_bound a x) Real.pi_pos.le]

theorem speed_formula (a : Axes p) (z : ℝ) :
    ‖p.G z‖^2 = p.δ^2 + (1-p.δ^2)*|Real.sin z|^2 := by
  rw [← sq,scal,a.gr,a.gi,sq_abs]
  linear_combination p.δ^2 * Real.sin_sq_add_cos_sq z

theorem near_speed (a : Axes p) (e : End y) (h : |x-y| ≤ Real.pi/2)
    (r : |z-y| ≤ |x-y|) : ‖p.G z‖ ≤ ‖p.G x‖ := by
  have u : |Real.sin z| ≤ |Real.sin x| := by
    rw [near_sine e (r.trans h),near_sine e h]
    have l : -(Real.pi/2) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨l.trans (abs_nonneg _),r.trans h⟩ ⟨l.trans (abs_nonneg _),h⟩ r
  have t : 0 ≤ 1-p.δ^2 := by nlinarith [p.pos,a.top]
  have w : ‖p.G z‖^2 ≤ ‖p.G x‖^2 := by
    rw [speed_formula a,speed_formula a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) u 2) t)
  nlinarith only [w,norm_nonneg (p.G x)]

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.distance_to_tip
#print axioms MigrationGeometry.Wave.Plane.Tip.near_speed
