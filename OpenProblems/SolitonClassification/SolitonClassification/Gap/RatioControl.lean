import SolitonClassification.Gap.SignedRatio

/-! # Bound the rates relative to the local amplitude, independent of the period. -/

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

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem impulse_full (t : ℝ) :
    |s.vI t|≤2*s.A.w t*|s.p.b|+12*s.A.w t*s.err t*s.height t^2 := by
  have u := mul_le_mul (c.w t).2
    (mul_le_of_le_one_right (abs_nonneg s.p.b) gamma_one)
    (mul_nonneg (abs_nonneg _) γ_pos.le) (mul_pos two_pos (s.wp t)).le
  have z : |s.W t*(s.p.b*γ)| ≤ 2*s.A.w t*|s.p.b| := by
    rw [abs_mul,abs_mul,abs_of_pos (c.wp t),abs_of_pos γ_pos]
    exact u
  linarith only [abs_sub_abs_le_abs_sub (s.vI t) (s.W t*(s.p.b*γ)),z,c.impulse t]

theorem divided_impulse (t : ℝ) :
    |s.vI t/s.root t|≤10*|s.p.b|+60*s.rad t*s.err t*s.height t := by
  have r := s.rp t
  have q := s.hp t
  have a : s.rad t^2≤5*s.root t := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left ((s.high t).trans (s.one_height t)) r.le).trans (c.root_low t)
  have i := mul_le_mul_of_nonneg_left (c.root_low t) (mul_pos (mul_pos r (s.err_pos t)) q).le
  have j := mul_le_mul_of_nonneg_right a (abs_nonneg s.p.b)
  rw [abs_div,abs_of_pos (c.root_pos t),div_le_iff₀ (c.root_pos t)]
  apply (c.impulse_full t).trans
  rw [←s.eq]
  linarith only [i,j]

theorem divided_mass (t : ℝ) :
    |s.key t*s.vL t/(2*s.mass t)|≤400*|s.p.b|+2025*s.rad t*s.err t*s.height t := by
  have r := s.rp t
  have d := mul_pos two_pos (c.mass_pos t)
  have a : s.rad t≤s.height t := (s.high t).trans (s.one_height t)
  have i := mul_le_mul_of_nonneg_left a (s.hp t).le
  have l : s.rad t*s.height t≤s.height t^2 := by linarith only [i]
  have j := mul_le_mul_of_nonneg_right (c.mass_low t) (abs_nonneg s.p.b)
  have k := mul_le_mul_of_nonneg_right (c.mass_low t)
    (mul_pos (mul_pos r (s.err_pos t)) (s.hp t)).le
  have m := mul_le_mul_of_nonneg_right l (mul_nonneg (s.wp t).le (abs_nonneg s.p.b))
  rw [abs_div,abs_of_pos d,div_le_iff₀ d,abs_mul]
  apply (mul_le_mul (c.key_le t) (c.mass t) (abs_nonneg _) (mul_pos two_pos r).le).trans
  linarith only [j,k,m]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.divided_impulse
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.divided_mass
