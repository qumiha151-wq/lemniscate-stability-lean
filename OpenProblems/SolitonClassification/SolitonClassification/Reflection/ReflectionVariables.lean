import SolitonClassification.Reflection.UniformGraphs

/-! # The count, the scaled phase length, and the augmented slow variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

abbrev Scale := ℝ × ℝ
abbrev Five (V : Type) := (V × V) × (V × V) × V
abbrev State := Five ℝ
abbrev Waves := Five Wave
abbrev Input := Scale × State

def initial (t : ℝ) : State := ((0,-D*t),(1,0),0)
def span (j : ℕ) := j*period/2
def phase (j : ℕ) := j*cycle/2

theorem span_eq (j : ℕ) : span j=√2*phase j := by rw [span,phase,period];ring

theorem span_pos {j : ℕ} (p : 0<j) : 0<span j := by
  have := period_pos
  unfold span;positivity

theorem phase_large : Tendsto phase atTop atTop := by
  have c : 0<cycle/2 := _root_.half_pos cycle_pos
  unfold phase
  simpa only [mul_div_assoc] using!
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const c

theorem span_large : Tendsto span atTop atTop := by
  simpa only [←span_eq] using! phase_large.const_mul_atTop (by positivity : (0:ℝ)<√2)

def phaseSampler := periodic phase_large
def readFive : Sampler Waves State :=
  let b := phaseSampler
  (b.pair b).pair ((b.pair b).pair b)

theorem pick_five (n : Index) (s : ℝ) (v : Waves) :
    readFive.pick n s v =
      ((phaseSampler.pick n s v.1.1,phaseSampler.pick n s v.1.2),
       (phaseSampler.pick n s v.2.1.1,phaseSampler.pick n s v.2.1.2),
        phaseSampler.pick n s v.2.2) := rfl

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.pick_five
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.span_large
