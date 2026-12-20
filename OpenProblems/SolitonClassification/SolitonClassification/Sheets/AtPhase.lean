import SolitonClassification.Sheets.ChartFrame

/-! # Exact launch and shift rules in the phase clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def At (p : Profile) (d θ : ℝ) :=
  ∀ f : Wave, ∀ s, atPhase f (p.slow.rate*(s+d))=atPhase f (p.slow.rate*s+θ)

variable {p : Profile} {d θ : ℝ}

theorem At.of_section (v : p.SectionAt d) : At p d 0 := by
  intro f s
  rw [add_zero,v]

theorem At.move (v : At p d θ) (t : ℝ) :
    At p (t+d) (p.slow.rate*t+θ) := by
  intro f s
  rw [←add_assoc,v,mul_add,add_assoc]

theorem At.shift (v : At p d θ) (k : ℕ) : At p (Cycles.duration p k+d) θ := by
  intro f s
  rw [←add_assoc,v,Cycles.duration,mul_add,mul_left_comm p.slow.rate,Motion.step,
    mul_div_cancel₀ _ p.slow.rate_pos.ne',add_right_comm,(at_p f).nat_mul k]

theorem At.gain (v : At p d θ) (g : p.slow.Chart) (s : ℝ) :
    Cycles.gain g (s+d)=1/((bodyAt g (s+d)).2+p.H⁻¹*
      atPhase (fast (bodyAt g (s+d)).1.1 (bodyAt g (s+d)).1.2) (p.slow.rate*s+θ)) := by
  rw [gain_eq,v]

theorem At.velocity (v : At p d θ) (H a b : ℝ) (z : Frame) (t : ℝ) :
    instantaneous H a b z (p.slow.rate*(t+d))=
      instantaneous H a b z (p.slow.rate*t+θ) := by
  unfold At at v
  simp only [instantaneous,sample,v]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.At.shift
