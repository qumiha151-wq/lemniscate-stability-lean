import SolitonClassification.Gap.SmallFactor

/-! # The local complex energy as a bounded principal part plus small corrections -/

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

theorem Estimate.raised {F : Support → ℝ → ℂ} {n m : ℕ} (h : PitchSize n F)
    (p : n≤m) : RegularSize m F := by
  obtain ⟨c,i,b⟩ := h
  obtain ⟨B,q,f⟩ := Size.b
  refine ⟨c*B,by positivity,fun s t => (b s t).trans ?_⟩
  have v := f s t
  rw [pow_zero,mul_one] at v
  rw [mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left v i.le) (pow_le_pow_right₀ (s.one_height _) p)
    (pow_pos (s.hp _) _).le (mul_pos i q).le

open Exponential
namespace Support
variable (s : Support)


def series (t : ℝ) := (s.gain t:ℂ)*s.part₁ t+s.gain t^2*(s.part₂ t-s.liftForce t)+
  s.gain t^3*s.third t

theorem principal_eq (t : ℝ) :
    principal (s.rad t) (s.rX t) (s.rY t)=(s.A.w t:ℂ)*(3*γ+s.point t^2) := by
  rw [principal,rX,rY,coord_scale,point,mul_pow,←Complex.ofReal_pow,s.eq]
  push_cast
  ring

theorem ε_gain (t : ℝ) : s.A.w t*s.gain t=s.ε := mul_div_cancel₀ _ (s.wp _).ne'
theorem weight_eq (t : ℝ) : s.weight t=s.A.w t*s.gain t^2 := by
  have h := s.wp t
  unfold weight gain
  field_simp

theorem core_eq (t : ℝ) :
    s.core t=principal (s.rad t) (s.rX t) (s.rY t)+
      (s.A.w t:ℂ)*(3*γ*(s.p.D-1)+s.p.D*s.series t) := by
  rw [s.principal_eq,core,localPair,s.weight_eq,←s.ε_gain t,series]
  push_cast
  ring

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.core_eq
