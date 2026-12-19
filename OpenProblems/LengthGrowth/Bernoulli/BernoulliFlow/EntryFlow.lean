import BernoulliFlow.EntryTheorem
import OneTurnFlow.Slice

/-! # The estimate for a physical slice at any time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

open OneTurnFlow LengthGrowth LengthGrowth.ActualFlow
open LengthGrowth.ActualFlow.ForwardImmersion

def normalized (p : ClosedFrenetCurve) (x : ℝ) :=
  (p.period/tau)*p.curvature (p.period/tau*x)

theorem slice (p : ClosedFrenetCurve)
    (zero : (∫ s in (0:ℝ)..p.period,p.curvature s)=0)
    (cap : 2*p.energy*p.period ≤ 4*π^2+74) :
    ∃ a : ℝ,rms (fun t => normalized p (t+a)-K t) < 0.299 := by
  exact physical (asPlane p) (by rw [curvature_match];exact zero)
    (by rw [product_match];exact cap)

theorem from_flow (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (zero : arcTurn (c.position 0) 0 c.period=0)
    {s : ℝ} (hs : 0 ≤ s) (cap : 2*c.normalizedProduct s ≤ 4*π^2+74) :
    ∃ a : ℝ,rms (fun t => normalized (profile c s) (t+a)-K t) < 0.299 := by
  rw [profile_eq c hs]
  apply slice
  · exact (c.nash_closed_turn_at hf hs).trans zero
  · rw [(c.regularPositionAt hs).closedFrenetCurve_energy]
    change 2*c.energy s*c.length s ≤ _
    rw [normalizedProduct] at cap
    linarith only [cap]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.slice
#print axioms BernoulliFlow.Entry.from_flow
