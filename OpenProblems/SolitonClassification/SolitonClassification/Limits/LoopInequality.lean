import SolitonClassification.Limits.ReturnArcEnergy

/-! # A single scalar inequality rules out every short loop -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


theorem return_bending {C s : ℝ} (a : Sized C z) (j : 1≤C)
    (l : s<t) (b : z.Y t=z.Y s) (r : ℝ) :
    r≤z.h*(C*(t-s)+r^2/2)*(t-s) := by
  have e : IntervalIntegrable z.density volume s t := z.density_c.intervalIntegrable _ _
  have k := intervalIntegral.integral_mono_on l.le (f:=fun x => r * |z.K x|)
    ((z.K_c.abs.intervalIntegrable _ _).const_mul r)
    (e.add (intervalIntegrable_const (c:=r^2/2))) (fun x _ => by
      change r * |z.K x| ≤ z.K x^2/2+r^2/2
      nlinarith [sq_nonneg (|z.K x|-r),sq_abs (z.K x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add e intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at k
  rcases le_or_gt r 0 with u|u
  · have c := zero_lt_one.trans_le j
    have p := z.hp
    have v := sub_pos.mpr l
    exact u.trans (by positivity)
  have m := mul_le_mul_of_nonneg_left (z.tangent_change l b) u.le
  linarith [mul_le_mul_of_nonneg_left k z.hp.le,
    mul_le_mul_of_nonneg_left (z.return_flux a j l b) z.hp.le]

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.return_bending
