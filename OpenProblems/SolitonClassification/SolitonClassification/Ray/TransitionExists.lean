import SolitonClassification.Ray.TurnGrowth

/-! # Every sufficiently long marked arc enters a positive-stress returning wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem transition :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/8 ∧ ∀ᶠ R in atTop,
      ∀ x : Shot, Near x (L^3) m → Mark x L R q → Turn x L R q c := by
  obtain ⟨c,h⟩ := width_exists b.pos b.tiny
  refine ⟨c,h.pos,h.bound.trans h.small,?_⟩
  filter_upwards [h.large L] with R i
  intro x n z
  have l : 0 < L := by linarith [b.base]
  exact ⟨z,h,i,(n.F 0 (left_mem_Icc.mpr (by positivity))).trans (by linarith [b.launch.small])⟩

end Bench

theorem turning_arcs {q : ℝ} (p : 0 < q) (t : q ≤ 1/10^13) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ R in atTop, ∀ β : ℝ, |β| ≤ δ →
      ∃ x : Shot, Turn x 1000 R q c ∧ x.bearing R = β ∧
        (∀ s ∈ Icc 0 (R^3), |x.θ s| ≤ 31*q) ∧
        ∀ u ∈ Icc 0 (c/4), 3*threshold q/R^4 + c/2*u ≤ ‖x.force R (1+u)‖ := by
  obtain ⟨a,m,b⟩ := prepare (L := 1000) le_rfl p (by linarith only [t]) (by linarith only [t])
  obtain ⟨δ,H,j,_,g⟩ := b.prescribe
  obtain ⟨c,k,_,d⟩ := b.transition
  refine ⟨c,δ,k,j,?_⟩
  filter_upwards [d,eventually_ge_atTop H] with R tr hr
  intro β h
  obtain ⟨u,v,i,l,z,e⟩ := g R hr β h
  have n := b.launch.box _ _ i l
  have f := tr _ n z
  exact ⟨family u v,f,e,b.small_angle n z.toStrip,fun _ w => f.linear w⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.transition
#print axioms ClosedSimilarity.Limits.Ray.turning_arcs
