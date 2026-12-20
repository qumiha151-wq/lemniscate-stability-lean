import SolitonClassification.Limits.IntegerReading

/-! # An estimate expressed solely through stress, winding and inflections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def countError (p : Profile) (u : ℝ) := measuredAngle p u-angle (stressRatio p)
def massError (p : Profile) (u : ℝ) := observedMass p u-massRatio (stressRatio p)
def stressError (p : Profile) (u : ℝ) :=
  scaledError p u (turns p u)-coefficient (stressRatio p)

structure Estimate (p : Profile) (u ε : ℝ) : Prop where
  counted : Counted p u
  positive : 1≤turns p u
  nearest : |miss p u|<π/2
  winding : |miss p u|<ε
  mass : |massError p u|<ε
  stress : |stressError p u|<ε
  inflection : |countError p u|<ε

theorem mass_cont : Continuous massRatio := by
  unfold massRatio quarterMass
  fun_prop

theorem coefficient_cont {x : ℝ} (i : 0<x) : ContinuousAt coefficient x := by
  have h := omega0_pos
  have k := D_pos
  unfold coefficient Q ellipseVariable
  fun_prop (disch:=positivity)

theorem measured_ratio {p : ℕ → Profile} {t : ℝ}
    (i : 0<t) (l : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (t^2))) :
    Tendsto (fun n => stressRatio (p n)) atTop (𝓝 t) := by
  simpa only [Real.sqrt_sq i.le] using! l.sqrt

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.mass_cont
#print axioms ClosedSimilarity.Limits.Selected.coefficient_cont
#print axioms ClosedSimilarity.Limits.Selected.measured_ratio
