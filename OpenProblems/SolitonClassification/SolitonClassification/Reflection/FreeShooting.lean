import SolitonClassification.Reflection.FullIndexSelection

/-! # The compact family realizes every interior limiting shape, even at the fold -/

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

namespace Axes

theorem shoot {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (T u H : Data ℝ) (Z : Path State), Realized a T u H Z ∧ T ⊤=angle a ∧
      ∀ᶠ j : ℕ in atTop, ∃ m n : ℕ, j≤n ∧ OddTurn (rotation (slice Z j)) m n := by
  obtain ⟨N,g,z,A,_,p⟩ := turn_family i
  obtain ⟨u,f,q⟩ := full_index (fun _ w => nearby p w)
  have v := p.self_of_nhds.arcs
  have w : ContinuousAt g (u ⊤) := f.symm ▸ v.height.continuousAt
  have b : ContinuousAt z (u ⊤) := f.symm ▸ v.smooth.continuousAt
  have c : ContinuousAt A (u ⊤) := f.symm ▸ p.self_of_nhds.smooth.continuousAt
  have l := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  rw [f] at l
  let H := diagonal (.id Index) (insertRoot u w)
  let T := diagonal (.id Index) (insertRoot u c)
  let Z := diagonalPath (insertRoot u b)
  have s (n : Index) : slice Z n=slice (z (u n)) n := rfl
  refine ⟨T,u,H,Z,⟨i,f,?_,?_,?_⟩,?_,q⟩
  · change g (u ⊤) ⊤=_
    rw [f,v.graph]
  · rw [s,f];exact v.top
  · filter_upwards [l.eventually p,eventually_ge_atTop N,eventually_gt_atTop 0]
      with j h n y
    rw [s]
    exact ⟨y,h.arcs.ratio,h.arcs.arc j (by exact_mod_cast n),(h.formula j n).symm⟩
  change A (u ⊤) ⊤=_
  rw [f,p.self_of_nhds.limit]

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.shoot
