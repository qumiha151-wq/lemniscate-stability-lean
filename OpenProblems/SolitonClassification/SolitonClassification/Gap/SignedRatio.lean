import SolitonClassification.Gap.MassError

/-! # Normalize angular impulse by the square root of the slow mass. -/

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

open Exponential
namespace Support
variable (s : Support)

def root (t : ℝ) := √(s.mass t)
def key (t : ℝ) := s.impulse t/s.root t
def vk (t : ℝ) := s.vI t/s.root t-s.key t*s.vL t/(2*s.mass t)

theorem key_period : Function.Periodic s.key s.l := by
  intro t
  rw [key,key,root,root,s.mass_period t,s.impulse_period t]

end Support

namespace Calm
variable {s : Support} (c : Calm s)
include c

theorem root_pos (t : ℝ) : 0<s.root t := sqrt_pos.mpr (c.mass_pos t)
theorem root_sq (t : ℝ) : s.root t^2=s.mass t := Real.sq_sqrt (c.mass_pos t).le

theorem key_d (t : ℝ) : HasDerivAt s.key (s.σ t*s.vk t) t := by
  have a : HasDerivAt s.root (s.σ t*s.vL t/(2*s.root t)) t :=
    (s.mass_d t).sqrt (c.mass_pos t).ne'
  have b := c.root_pos t
  apply ((s.impulse_d t).div a b.ne').congr_deriv
  rw [Support.vk,Support.key,←c.root_sq]
  field_simp

theorem mass_low (t : ℝ) : s.A.w t*s.height t^2≤25*s.mass t := by
  have i := mul_le_mul (c.w t).1 (c.below t) (sq_nonneg _) (c.wp t).le
  have j := c.mass_pos t
  rw [Support.mass] at j ⊢
  linarith only [i,j]

theorem root_low (t : ℝ) : s.rad t*s.height t≤5*s.root t := by
  apply le_of_sq_le_sq _ (mul_pos (by norm_num) (c.root_pos t)).le
  rw [mul_pow,mul_pow,c.root_sq,s.eq]
  norm_num
  exact c.mass_low t

theorem key_sq (t : ℝ) : s.key t^2*s.sumSq t=s.W t*s.Y t^2 := by
  have j := c.wp t
  have k := one_pos.trans_le (s.sq_one t)
  rw [Support.key,div_pow,c.root_sq,Support.mass,Support.impulse]
  field_simp

theorem key_le (t : ℝ) : |s.key t|≤2*s.rad t := by
  have q : s.Y t^2≤s.sumSq t := by
    rw [Support.sumSq];linarith [γ_pos,sq_nonneg (s.X t)]
  have y := mul_le_mul (c.w t).2 q (sq_nonneg _) (mul_pos two_pos (s.wp t)).le
  have v : s.key t^2≤2*s.A.w t := by
    apply le_of_mul_le_mul_right _ (one_pos.trans_le (s.sq_one t))
    rwa [c.key_sq]
  apply le_of_sq_le_sq _ (mul_pos two_pos (s.rp t)).le
  rw [sq_abs,mul_pow,s.eq]
  linarith only [v,s.wp t]

end Calm

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.key_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Calm.key_le
