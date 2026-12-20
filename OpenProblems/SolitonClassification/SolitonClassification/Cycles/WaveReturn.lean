import SolitonClassification.Cycles.SupportFromSample

/-! # The exact wave count in the recovered support period -/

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

theorem run_of_sample {m : ℕ} (i : 0<m) {s : ℝ}
    (b : bodyAt g (s+m*p.slow.step)=bodyAt g s) :
    ∃ v, p.Runs g v m := by
  obtain ⟨k,e⟩ := p.runs (support_from_sample g i b) g
  have u := e.translate s
  rw [add_sub_cancel] at u
  have l : k=m := by
    have a := mul_right_cancel₀ p.slow.step_pos.ne' (add_left_cancel (g.time.injective u))
    exact_mod_cast a
  exact ⟨_,l ▸ e⟩

theorem run_equivalence {m : ℕ} (i : 0<m) (s : ℝ) :
    (∃ v, p.Runs g v m) ↔ bodyAt g (s+m*p.slow.step)=bodyAt g s := by
  constructor
  · rintro ⟨_,l⟩
    exact sampled_period g l s
  exact run_of_sample g i

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.run_equivalence
