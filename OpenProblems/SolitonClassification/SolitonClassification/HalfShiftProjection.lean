import SolitonClassification.ZeroTurnScalarPolynomial

noncomputable section
open Real
namespace ClosedSimilarity.HalfShift

/-- Coefficients in absolute value, reference radius and magnitude
of the second harmonic of a linear combination of the two columns. -/
structure Columns where
  alpha : ℝ
  beta : ℝ
  r : ℝ
  second : ℝ
  ap : 0 ≤ alpha
  bp : 0 ≤ beta
  rp : 0 ≤ r
  radius : r^2 = (0.563*alpha)^2 + (0.154*beta)^2
  error : r ≤ second + 0.061*alpha + 0.049*beta

theorem cauchy_pair (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  linarith only [sq_nonneg (a*y-b*x)]

namespace Columns
variable (C : Columns)

/-- The perturbation of the second harmonic has norm at most 0.337 r. -/
theorem separation : 0.663*C.r ≤ C.second := by
  have cs := cauchy_pair 0.1084 0.3182 (0.563*C.alpha) (0.154*C.beta)
  rw [←C.radius] at cs
  have e : 0.1084*(0.563*C.alpha) + 0.3182*(0.154*C.beta) ≤ 0.337*C.r := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) C.rp)
    linarith only [cs,sq_nonneg C.r]
  linarith only [C.error,e,C.ap,C.bp]

theorem independent (zero : C.second ≤ 0) : C.alpha = 0 ∧ C.beta = 0 := by
  have r : C.r = 0 := by linarith only [C.rp,C.separation,zero]
  have e := C.radius
  rw [r] at e
  constructor
  · nlinarith only [e,sq_nonneg C.beta]
  · nlinarith only [e,sq_nonneg C.alpha]

end Columns

/-- L is the projection of a unit vector u with no second harmonic.
The scalar s is the norm of L and D is the norm of u-L. -/
structure Projection extends Columns where
  s : ℝ
  D : ℝ
  sp : 0 ≤ s
  dp : 0 ≤ D
  unit : s^2 + D^2 = 1
  residual : second ≤ s*D
  trivial : alpha = 0 → beta = 0 → s = 0

namespace Projection
variable (P : Projection)

theorem d_pos : 0 < P.D := by
  by_contra! bad
  have dz := le_antisymm bad P.dp
  have cs := P.residual
  rw [dz,mul_zero] at cs
  have coeff := P.toColumns.independent cs
  have zero := P.trivial coeff.1 coeff.2
  have unit := P.unit
  rw [zero,dz] at unit
  norm_num at unit

theorem radius_bound : P.r ≤ 1.51*P.s*P.D := by
  linarith only [P.toColumns.separation,P.residual,P.rp]

/-- The weighted squared radius after including the complementary norm.
This homogeneous form avoids division by D. -/
theorem weighted : P.D^2+1.50*((0.563*P.alpha)^2 + (0.154*P.beta)^2) ≤ 1.431 := by
  have rg := pow_le_pow_left₀ P.rp P.radius_bound 2
  rw [←P.radius]
  have d : P.D^2 = 1-P.s^2 := by linarith only [P.unit]
  have prod : P.D^2*(1+3.43*P.s^2) ≤ 1.431 := by
    rw [d]
    linarith only [sq_nonneg (3.43*P.s^2-1.215)]
  linarith only [rg,prod,sq_nonneg (P.s*P.D)]

/-- The second Cauchy inequality in the force estimate. -/
theorem combined :
    0.051*(0.563*P.alpha) + 0.096*√(P.D^2+1.50*(0.154*P.beta)^2) ≤ 0.126 := by
  let x := 0.563*P.alpha
  let y := √(P.D^2+1.50*(0.154*P.beta)^2)
  have shape : 1.50*x^2+y^2 ≤ 1.431 := by
    dsimp only [x,y]
    rw [sq_sqrt (by positivity)]
    linarith only [P.weighted]
  change 0.051*x+0.096*y ≤ 0.126
  apply le_of_sq_le_sq _ (by norm_num)
  have cs : (0.051*x+0.096*y)^2 ≤ (0.051^2/1.50+0.096^2)*(1.50*x^2+y^2) := by
    linarith only [sq_nonneg (0.051*y - 1.50*0.096*x)]
  linarith only [cs,shape]

end Projection
end ClosedSimilarity.HalfShift
#print axioms ClosedSimilarity.HalfShift.Projection.d_pos
#print axioms ClosedSimilarity.HalfShift.Projection.combined
