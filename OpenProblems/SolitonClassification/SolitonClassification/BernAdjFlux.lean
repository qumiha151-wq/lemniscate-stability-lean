import SolitonClassification.BernAdjWeight

noncomputable section
open Set Real
namespace ClosedSimilarity.BernAdj

set_option maxHeartbeats 700000 in
theorem test_deriv (x : ℝ) :
    HasDerivAt (fun t => h t * sin t) (h x * cos x / 2 - 2/3 * B x) x := by
  have dc := Real.hasDerivAt_cos x
  have ds := Real.hasDerivAt_sin x
  have du := (((dc.const_mul 3).add_const 2).pow 2).mul
    (((dc.const_mul 2).const_sub 5).add (dc.pow 2))
  apply (du.mul ds).congr_deriv
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, h, B]
  linear_combination
    -(52 + 50 * cos x - 18 * cos x ^ 2 + 36 * cos x ^ 3) *
      (Real.sin_sq_add_cos_sq x)

theorem B_deriv (x : ℝ) : HasDerivAt B (-(3/2) * C x) x := by
  have dc := Real.hasDerivAt_cos x
  have d1 := ((dc.const_mul 40).const_add 52).sub ((dc.pow 2).const_mul 96)
  have d2 := (d1.sub ((dc.pow 3).const_mul (53/2))).add ((dc.pow 4).const_mul 21)
  apply ((d2.sub ((dc.pow 5).const_mul (81/2))).const_mul (3/2)).congr_deriv
  simp only [C]
  ring

set_option maxHeartbeats 700000 in
theorem C_deriv (x : ℝ) :
    HasDerivAt C (15/8 * h x * cos x + 11/4 * B x - R x / 16) x := by
  have dc := Real.hasDerivAt_cos x
  have d1 := ((dc.const_mul 192).const_sub 40).sub ((dc.pow 2).const_mul (159/2))
  have d2 := (d1.add ((dc.pow 3).const_mul 84)).sub ((dc.pow 4).const_mul (405/2))
  apply ((Real.hasDerivAt_sin x).mul d2).congr_deriv
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, h, B, R]
  linear_combination
    (192 + 159 * cos x - 252 * cos x ^ 2 + 810 * cos x ^ 3) *
      (Real.sin_sq_add_cos_sq x)

set_option maxHeartbeats 900000 in
theorem flux_deriv (A : ArcData) (s : ℝ) (hk : A.k s ≠ 0) :
    HasDerivAt (flux A)
      (-(A.k s) * R (A.x s) * A.d s / 24 -
       9/4 * h (A.x s) * (A.y s + 5/3 * A.k s * A.d s) *
         (A.v s * sin (A.x s) - A.k s ^ 2 * cos (A.x s) / 3) / A.k s ^ 2) s := by
  have dg := (test_deriv (A.x s)).comp s (A.dx s)
  have db := (B_deriv (A.x s)).comp s (A.dx s)
  have dc := (C_deriv (A.x s)).comp s (A.dx s)
  have df := ((((dg.const_mul (9/4)).mul (A.dy s)).div (A.dk s) hk).add
    (db.mul (A.dz s))).add (dc.mul (A.dd s))
  have ef : flux A = (fun t => 9/4 * (h (A.x t) * sin (A.x t)) * A.y t / A.k t +
      B (A.x t) * A.z t + C (A.x t) * A.d t) := by
    funext t
    rw [flux]
    ring
  rw [ef]
  apply df.congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply]
  field_simp
  ring

end ClosedSimilarity.BernAdj
