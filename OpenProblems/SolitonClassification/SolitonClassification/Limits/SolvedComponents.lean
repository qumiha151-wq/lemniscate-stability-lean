import SolitonClassification.Limits.InvertAngle

/-! # Recover the four scalar equations from the implicit solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def chi (z : Box) := atPhase z.1
def eta (z : Box) := atPhase z.2.1
def u (z : Box) := atPhase z.2.2.1
def h (z : Box) := atPhase z.2.2.2
def lapse (z : Box) := atPhase (slowTime z)
def twist (z : Box) := atPhase (spinRate z)
def force (z : Box) := atPhase (normal z)

theorem lapse_eq (z : Box) (x : ℝ) : lapse z x=u z x*h z x := rfl

theorem force_eq (z : Box) (x : ℝ) :
    force z x= -chi z x*V (x+crest)-eta z x*M (x+crest)^2 := by
  rw [←at_m,←at_v];rfl

theorem twist_eq (z : Box) (x : ℝ) :
    twist z x=M (x+crest)^2*force z x*u z x^2*lapse z x := by rw [←at_m];rfl

namespace Solved
variable {e y : ℝ} {z : Box} (a : Solved e y z)
include a

theorem components :
    z.1=e • invert (xRate z) ∧ z.2.1=y • (1:Wave)+e • invert (yRate z) ∧
    z.2.2.1=1+e • invert (uRate z) ∧ z.2.2.2=1+e • correction z := by
  have i := a.equation
  rw [residual,sub_eq_zero,sub_eq_iff_eq_add'] at i
  have v := congrArg Prod.fst i
  have w := congrArg Prod.snd i
  exact ⟨by simpa [base,update] using v,congrArg Prod.fst w,
    congrArg (fun t => t.2.1) w,congrArg (fun t => t.2.2) w⟩

end Solved

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Solved.components
