import SolitonClassification.Limits.ClosedLocalization

/-! # The coefficient of the resonant mode is strictly negative at both circles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

def lead (q : ℝ) := drift.P+drift.S*q^2
def longitudinal (q : ℝ) := drift.A+drift.C*q^2
def transverse (q : ℝ) := drift.P+3*drift.S*q^2
def rate (q : ℝ) := 2*q/3

theorem projected {q : ℝ} (s : q^2=3*γ) :
    (longitudinal q+transverse q)/2=Q 0 := by
  rw [longitudinal,transverse,s,drift,Q,offset,slope]
  dsimp only
  have d := drift_combination γ h 0
  dsimp only at d
  linear_combination d

theorem nonzero {q : ℝ} (s : q^2=3*γ) :
    longitudinal q+transverse q≠0 := by
  have i := projected s
  rw [Q,mul_zero,add_zero] at i
  linarith only [i,offset_pos]

theorem moving {q : ℝ} (s : q^2=3*γ) : rate q≠0 := by
  have i : q≠0 := by intro g;rw [g] at s;nlinarith [γ_pos]
  unfold rate
  exact div_ne_zero (mul_ne_zero two_ne_zero i) (by norm_num)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.projected
#print axioms ClosedSimilarity.Limits.Selected.Response.nonzero
#print axioms ClosedSimilarity.Limits.Selected.Response.moving
