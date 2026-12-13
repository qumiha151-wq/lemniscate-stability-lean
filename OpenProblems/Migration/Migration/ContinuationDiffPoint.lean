import Migration.ContinuationHorizon

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


private theorem four_squares (a b c d : ℝ) :
    (-(5/2)*(a+b)+(c+d))^2 ≤ 25*a^2 + 25*b^2 + 4*c^2 + 4*d^2 := by
  nlinarith only [sq_nonneg (5/2*(a+b)+(c+d)),sq_nonneg (a-b),sq_nonneg (c-d)]

/-- The difference estimate only needs integral control of second derivatives. -/
theorem forcing_diff_point {v w u z p q B D : ℝ} (_hb : 0≤B)
    (hv : v^2≤B) (hu : u^2≤B) (hd : (v-u)^2≤D)
    (hp : |p|≤16*B^3) (hq : (p-q)^2≤4096*B^4*D) :
    ((-(5/2)*v^2*w+v*p) - (-(5/2)*u^2*z+u*q))^2 ≤
      25*B^2*(w-z)^2 + (100*B*D)*z^2 + 1024*B^6*(v-u)^2 + (16384*B^4*D)*u^2 := by
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg v) hv 2) (sq_nonneg (w-z))
  have su : (v+u)^2 ≤ 4*B := by nlinarith only [hv,hu,sq_nonneg (v-u)]
  have b := mul_le_mul_of_nonneg_right (mul_le_mul hd su (sq_nonneg _)
    ((sq_nonneg _).trans hd)) (sq_nonneg z)
  have ps := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at ps
  have c := mul_le_mul_of_nonneg_right ps (sq_nonneg (v-u))
  have d := mul_le_mul_of_nonneg_right hq (sq_nonneg u)
  have bound := four_squares (v^2*(w-z)) ((v-u)*(v+u)*z) ((v-u)*p) (u*(p-q))
  nlinarith only [bound,a,b,c,d]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.forcing_diff_point
