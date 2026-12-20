import SolitonClassification.Gap.SlowMass

/-! # Control the change in quadratic terms at the corrected state. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem product_error {x y u v e h : ℝ} (a : |x-u|≤e*h) (b : |y-v|≤e*h)
    (c : |x|≤2*h) (d : |v|≤h) :
    |x*y-u*v|≤3*e*h^2 := by
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul c b (abs_nonneg _) ((abs_nonneg _).trans c),
    mul_le_mul a d (abs_nonneg _) ((abs_nonneg _).trans a)]

theorem square_error {x u e h : ℝ} (a : |x-u|≤e*h) (c : |x|≤2*h) (d : |u|≤h) :
    |x^2-u^2|≤3*e*h^2 := by
  rw [sq,sq u]
  exact product_error a a c d

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem vx (t : ℝ) :
    |s.vx t-meanX s.p.a (s.X t) (s.Y t)|≤3*s.err t*s.height t^2 := by
  have i := square_error (s.x_error t) (c.x t) (s.x_le t)
  have j := square_error (s.y_error t) (c.y t) (s.y_le t)
  have k := s.vx_error t
  unfold meanX at k ⊢
  rw [abs_le] at i j k ⊢
  constructor <;> linarith

theorem vy (t : ℝ) :
    |s.vy t-meanY s.p.b (s.X t) (s.Y t)|≤3*s.err t*s.height t^2 := by
  have i := product_error (s.x_error t) (s.y_error t) (c.x t) (s.y_le t)
  have k := s.vy_error t
  unfold meanY at k ⊢
  rw [abs_le] at i k ⊢
  constructor <;> linarith

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.vx
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.vy
