import SolitonClassification.Gap.RelativeAngle

/-! # A common orientation for every phase, with an increasing angular coordinate. -/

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

def sig := if 0≤s.Y 0 then (1:ℝ) else -1
def dial (t : ℝ) := -s.sig*s.Ψ t
def pace (t : ℝ) := -s.sig*s.vψ t

theorem sign : s.sig=1 ∨ s.sig= -1 := by
  unfold sig
  split <;> simp

theorem unit : |s.sig|=1 := by rcases s.sign with h|h <;> simp [h]

theorem dial_d (t : ℝ) : HasDerivAt s.dial (s.σ t*s.pace t) t := by
  apply ((s.Ψ_d t).const_mul (-s.sig)).congr_deriv
  rw [pace,mul_left_comm]

theorem dial_inc : |s.dial s.l-s.dial 0|= |s.α| := by
  rw [dial,dial,←mul_sub,s.Ψ_inc,abs_mul,abs_neg,s.unit,one_mul]

theorem yc : Continuous s.Y := continuous_iff_continuousAt.mpr fun t => (s.Y_d t).continuousAt

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d

theorem orient (t : ℝ) : s.sig*s.Y t=|s.Y t| := by
  unfold Support.sig
  split
  next a =>
    have i : 0≤s.Y t := by
      by_contra! u
      obtain ⟨x,e⟩ := intermediate_value_univ t 0 s.yc ⟨u.le,a⟩
      exact d.y_ne x e
    rw [one_mul,abs_of_nonneg i]
  next a =>
    have i : s.Y t≤0 := by
      by_contra! u
      obtain ⟨x,e⟩ := intermediate_value_univ 0 t s.yc ⟨(not_le.mp a).le,u.le⟩
      exact d.y_ne x e
    rw [neg_one_mul,abs_of_nonpos i]

theorem pace (t : ℝ) : |s.Y t|≤4*s.pace t := by
  have h := le_abs_self (s.sig*(s.vψ t+s.Y t/3))
  rw [abs_mul,s.unit,one_mul] at h
  rw [Support.pace]
  linarith only [h,d.precise_angle t,d.orient t]

theorem positive (t : ℝ) : 0<s.pace t := by linarith only [d.pace t,abs_pos.mpr (d.y_ne t)]

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.orient
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.positive
