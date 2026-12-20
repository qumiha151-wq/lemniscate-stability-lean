import SolitonClassification.Transverse.ImpactLimit

/-! # Difference estimates near the incoming straight direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open FrozenStress

def Quiet (z : Orbit) (x : ℝ) : Prop :=
  |z.k x| ≤ 1/1000 ∧ |z.v x| ≤ 1/1000 ∧ |z.f x| ≤ 1/1000 ∧ 1/2 ≤ z.g x

namespace Quiet

variable {z y : Orbit} {x : ℝ}

theorem circle (z : Orbit) (x : ℝ) : z.f x^2 + z.g x^2 = 1 := by
  rw [Orbit.f,Orbit.g,neg_sq,z.unit]

theorem close (i : Quiet z x) : |z.g x-1| ≤ 1/100 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) i.2.2.1 2
  rw [sq_abs] at a
  have b := i.2.2.2
  rw [abs_le]
  constructor <;> nlinarith only [a,b,circle z x,sq_nonneg (z.f x)]

theorem compare (i : Quiet z x) (j : Quiet y x) :
    |z.g x-y.g x| ≤ |z.f x-y.f x| := by
  have h : (z.g x-y.g x)*(z.g x+y.g x) = -(z.f x-y.f x)*(z.f x+y.f x) := by
    linarith only [circle z x,circle y x]
  have a : 1 ≤ |z.g x+y.g x| :=
    (show 1 ≤ z.g x+y.g x by linarith only [i.2.2.2,j.2.2.2]).trans (le_abs_self _)
  have b : |z.f x+y.f x| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith only [i.2.2.1,j.2.2.1])
  calc
    _ ≤ |z.g x-y.g x| * |z.g x+y.g x| := le_mul_of_one_le_right (abs_nonneg _) a
    _ = |z.f x-y.f x| * |z.f x+y.f x| := by rw [← abs_mul,h,abs_mul,abs_neg]
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) b

end Quiet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Quiet.compare
