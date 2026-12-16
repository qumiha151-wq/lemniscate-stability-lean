import Migration.WavePoleControl

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def remSlope := slope + factor + 2 * remCost

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

theorem speed_derivative (a : Axes p) (x : ℝ) :
    |p.H x| ≤ 2*‖p.G x‖ := by
  rw [Base.H,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have g := lagrange (p.X x) (p.G x)
  rw [sq,sq] at g
  have m := mul_le_of_le_one_left (sq_nonneg ‖p.G x‖)
    (show ‖p.X x‖^2 ≤ 1 by nlinarith [sizeX a x,norm_nonneg (p.X x)])
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  nlinarith only [g,m,sq_nonneg (area (p.X x) (p.G x)), norm_nonneg (p.G x),
    sq_abs (scal (p.X x) (p.G x))]

def velocity (p : Base) (v : ℝ → ℂ) (x : ℝ) :=
  (remDer p v x - p.H x * remRatio p v x) / p.M x

namespace Load
variable (l : Load p v K)
include l

theorem rem_jet (x : ℝ) : HasDerivAt (remRatio p v) (velocity p v x) x := by
  have m := (p.positive x).ne'
  convert (l.remD x).div (p.first x) m using 1 <;> try rfl
  unfold velocity remRatio
  field_simp

theorem bound_velocity (x : ℝ) : |velocity p v x| * ‖p.G x‖ ≤ remSlope*K := by
  have g := norm_pos_iff.mpr (p.regular x)
  rw [velocity,abs_div,abs_of_pos (p.positive x),normM,div_mul_eq_mul_div,
    pow_two,← div_div, mul_div_cancel_right₀ _ g.ne',div_le_iff₀ g]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (l.remBound x) (mul_le_mul (speed_derivative l.toAxes x)
    (l.regular_ratio x) (abs_nonneg _) (by positivity))).trans
  exact le_of_eq (by unfold remSlope; ring)

end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.speed_derivative
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.bound_velocity
