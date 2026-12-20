import SolitonClassification.Limits.ExactLift

/-! # The exact angular multiplier for supports with unrestricted return angles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

def marker (p : Profile) (u : ℝ) := (p.H:ℂ)^2*(spin (2*p.totalTurn u)-1)

theorem potential_shift {u : ℝ} (j : p.SupportLap u) (q x : ℝ) :
    potential (viewArc g) q p.H (x+u)=
      spin (2*p.totalTurn u)*potential (viewArc g) q p.H x := by
  obtain ⟨a,b,c⟩ := view_return g j x
  simp only [potential,Arc.argument,Selected.corrected,coreRe,coreIm,a,b,c,
    sampled_return g j x,lift_step g j x,mul_add (2:ℝ),spin_add]
  ring

variable {u : ℝ} {k : ℕ} (v : p.Runs g u k)
include v

theorem relative_end (d : ℝ) :
    relative g d (span p.slow.rate k)=p.totalTurn u := by
  have h : atTime g d (span p.slow.rate k)=atTime g d 0+u := by
    rw [atTime,atTime,zero_add,add_comm]
    exact v.translate d
  rw [relative,origin,h,lift_step g v.lap,add_sub_cancel_left]

theorem final_value (q d : ℝ) :
    functionAt g q d (span p.slow.rate k)=
      spin (2*p.totalTurn u)*functionAt g q d 0 := by
  have h : atTime g d (span p.slow.rate k)=atTime g d 0+u := by
    rw [atTime,atTime,zero_add,add_comm]
    exact v.translate d
  rw [functionAt,functionAt,h,potential_shift g v.lap,mul_left_comm]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.relative_end
#print axioms ClosedSimilarity.Limits.Profile.final_value
