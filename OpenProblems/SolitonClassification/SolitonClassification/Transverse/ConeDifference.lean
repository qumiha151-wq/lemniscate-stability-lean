import SolitonClassification.Transverse.CubicDifference

/-! # A positive derivative for the indefinite difference form -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Cone

def size (a b c : ℝ) := |a|+|b|+|c|
def energy (a b c : ℝ) := a^2+b^2+c^2
def form (a b c : ℝ) := 2*(a+b+c)^2-5*energy a b c
def change (a b c u v : ℝ) :=
  4*(a+b+c)*(a+b+c+u+v)-10*(a*b+b*(c+u)+c*(a+v))

theorem total (a b c : ℝ) : (a+b+c)^2 ≤ 3*energy a b c := by
  unfold energy
  nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

theorem sum_le (a b c : ℝ) : |a+b+c| ≤ size a b c :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem size_sq (a b c : ℝ) : size a b c^2 ≤ 3*energy a b c := by
  simpa only [energy,size,sq_abs] using total |a| |b| |c|

theorem cost {x y u t : ℝ} (a : |x| ≤ t) (b : |y| ≤ t) (e : |u| ≤ t/100) :
    -(14/100)*t^2 ≤ (4*x-10*y)*u := by
  have d := abs_sub (4*x) (10*y)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<10)] at d
  have f : |4*x-10*y| ≤ 14*t := by linarith only [a,b,d]
  have g := mul_le_mul f e (abs_nonneg _) ((abs_nonneg _).trans f)
  rw [← abs_mul] at g
  linarith only [(abs_le.mp g).1]

theorem increase {a b c u v : ℝ} (i : |u| ≤ size a b c/100) (j : |v| ≤ size a b c/100) :
    energy a b c ≤ change a b c u v := by
  have x : |b| ≤ size a b c := by unfold size;linarith only [abs_nonneg a,abs_nonneg c]
  have y : |c| ≤ size a b c := by unfold size;linarith only [abs_nonneg a,abs_nonneg b]
  have p := cost (sum_le a b c) x i
  have q := cost (sum_le a b c) y j
  have s := size_sq a b c
  have t := total a b c
  unfold energy at *
  unfold change
  linarith only [p,q,s,t,sq_nonneg a,sq_nonneg b,sq_nonneg c]

end Cone

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cone.increase
