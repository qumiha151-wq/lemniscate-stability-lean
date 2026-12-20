import SolitonClassification.Transverse.QuietDifference

/-! # Small Lipschitz errors around the cyclic linearization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open FrozenStress
namespace Quiet
variable {z y : Orbit} {x : ℝ}

theorem cubic {a b : ℝ} (u : |a| ≤ 1/1000) (v : |b| ≤ 1/1000) :
    |(a^3-b^3)/2| ≤ |a-b|/100 := by
  rw [show (a^3-b^3)/2=(a-b)*((a^2+a*b+b^2)/2) by ring,abs_mul,div_eq_mul_one_div |a-b|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have e := pow_le_pow_left₀ (abs_nonneg _) u 2
  have f := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at e f
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b],
    by linarith only [e,f,sq_nonneg (a-b)]⟩

theorem normal (i : Quiet z x) (j : Quiet y x) :
    |z.k x*z.g x-y.k x*y.g x-(z.k x-y.k x)| ≤
      (|z.k x-y.k x|+|z.f x-y.f x|)/100 := by
  rw [show z.k x*z.g x-y.k x*y.g x-(z.k x-y.k x) =
    (z.k x-y.k x)*(z.g x-1)+y.k x*(z.g x-y.g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have b := mul_le_mul j.1 (i.compare j) (abs_nonneg _) (by norm_num)
  linarith only [b,mul_le_mul_of_nonneg_left i.close (abs_nonneg (z.k x-y.k x)),
    abs_nonneg (z.f x-y.f x)]

end Quiet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Quiet.normal
