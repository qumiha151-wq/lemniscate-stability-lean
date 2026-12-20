import SolitonClassification.Cycles.SamplePiece

/-! # A chain of exact successive flights, with no symmetry restriction -/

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

def Safe (g : p.slow.Chart) := ∀ m s, (controls p m,bodyAt g s)∈arena

theorem high_safe {δ : ℝ} (d : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → ∀ g : p.slow.Chart, Safe g := by
  obtain ⟨R,f⟩ := safe_phase d
  refine ⟨R,fun p b v g m s => ⟨g.live _,?_⟩⟩
  rintro _ ⟨θ,rfl⟩
  exact f p b v g _ θ

def vertices (d : ℝ) (m i : ℕ) := bodyAt g (duration p (i*m)+d)

theorem section_shift {p : Profile} {d : ℝ} (v : p.SectionAt d) (k : ℕ) :
    p.SectionAt (duration p k+d) := by
  intro f s
  rw [←add_assoc,v f,duration,mul_add,mul_left_comm p.slow.rate,Motion.step,
    mul_div_cancel₀ _ p.slow.rate_pos.ne',(at_p f).nat_mul k]

theorem chain (a : Safe g) {d : ℝ} (v : p.SectionAt d) (m : ℕ) :
    Steps (controls p m) (2*m) (vertices g d m) := by
  intro i
  let r := duration p (i*m)+d
  refine ⟨piece g r m,⟨?_,fun _ _ => a _ _,fun s _ =>
    (piece_d g (section_shift v (i*m)) m s (a _ _)).hasDerivWithinAt⟩,?_⟩
  · rw [piece,mul_zero,zero_add];rfl
  rw [piece,mul_one,vertices]
  apply congrArg (bodyAt g)
  unfold r duration
  push_cast
  ring

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.high_safe
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.section_shift
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.chain
