import SolitonClassification.Gap.NearestTurn

/-! # Nearest multiple of pi in the entire intermediate-stress regime -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

def relativeMiss (p : Circuit) (l : ℝ) :=
  (Physical.turn p l/((index (Physical.turn p l):ℝ)*π)-1)/relativeScale p

namespace Intermediate
variable {p : ℕ → Circuit} {l : ℕ → ℝ} (i : Intermediate p)
include i

theorem relative_small : Tendsto (fun n => relativeScale (p n)) atTop (𝓝 0) := by
  have k := (i.scale.pow 2).mul (i.thin.pow 2)
  norm_num at k
  refine k.congr fun n => ?_
  have u := i.pos n
  rw [relativeScale,separation,←floor_sq u]
  field_simp

theorem fine (j : ∀ n, (p n).SupportLap (l n)) (c : ∃ C, ∀ n, |Physical.turn (p n) (l n)|≤C) :
    FineTurn (fun n => Physical.turn (p n) (l n)) (fun n => relativeScale (p n)) :=
  ⟨i.relative_small,c,i.drift_law j c⟩

theorem angle_law (j : ∀ n, (p n).SupportLap (l n)) (c : ∃ C, ∀ n, |Physical.turn (p n) (l n)|≤C) :
    (∀ᶠ n in atTop, 0<(index (Physical.turn (p n) (l n)):ℝ)*Physical.turn (p n) (l n)) ∧
    Tendsto (fun n => relativeMiss (p n) (l n)) atTop (𝓝 (3/16*(23/36-7*γ^2/4))) :=
  ⟨(i.fine j c).oriented,(i.fine j c).nearest⟩

end Intermediate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.angle_law
