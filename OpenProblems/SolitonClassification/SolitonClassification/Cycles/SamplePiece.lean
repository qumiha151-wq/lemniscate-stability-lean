import SolitonClassification.Cycles.MotionInChart

/-! # From the continuous phase flow to one interval of an arbitrary number of full waves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} (g : p.slow.Chart)

def duration (p : Profile) (m : ℕ) := m*p.slow.step
def controls (p : Profile) (m : ℕ) : Control :=
  ((duration p m,p.H⁻¹),p.a-1,p.b)

def piece (d : ℝ) (m : ℕ) (s : ℝ) := bodyAt g (duration p m*s+d)

theorem rate_duration (p : Profile) (m : ℕ) :
    p.slow.rate*duration p m=phase (2*m) := by
  rw [duration,mul_left_comm,Motion.step,mul_div_cancel₀ _ p.slow.rate_pos.ne',phase]
  push_cast
  ring

theorem piece_d {d : ℝ} (i : p.SectionAt d) (m : ℕ) (s : ℝ)
    (l : (controls p m,piece g d m s)∈arena) :
    HasDerivAt (piece g d m)
      (sampler.pick (2*m:ℕ) s (force3 (controls p m,piece g d m s))) s := by
  have k := (body_d g (duration p m*s+d)).scomp s
    (((hasDerivAt_id' s).const_mul (duration p m)).add_const d)
  rw [mul_one,gain_eq,scaled_sample,translated_sample i,i _ (duration p m*s),
    ←mul_assoc,rate_duration] at k
  have w := sampled (2*m) (duration p m) p.H⁻¹ (p.a-1) p.b (piece g d m s).1.1
    (piece g d m s).1.2 (piece g d m s).2 s l
  exact k.congr_deriv w.symm

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.rate_duration
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.piece_d
