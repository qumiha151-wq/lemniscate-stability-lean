import SolitonClassification.Reflection.FallingWidth

/-! # Uniform stress approximation for all reflected profiles -/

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

namespace Sequence
variable {a : ℝ} {P : ℕ → Journey} (b : Sequence a P)
include b

theorem close_state {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ s∈Icc (0:ℝ) 1, ‖(P j).z s-reference a (quarterMass a) s‖<ε := by
  obtain ⟨Z,t,u⟩ := b.paths
  filter_upwards [u,(fiber_limit Z).eventually (Metric.ball_mem_nhds _ i)] with j e l s h
  have v : ‖fiber j Z-fiber ⊤ Z‖<ε := by rwa [←dist_eq_norm]
  rw [e,←t h]
  exact lt_of_le_of_lt ((fiber j Z-fiber ⊤ Z).norm_coe_le_norm (clip s)) v

theorem close_w {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ s∈Icc (0:ℝ) 1, |(P j).arc.w s-baseline a s|<ε := by
  filter_upwards [b.close_state i] with j c s h
  have e := c s h
  rw [Journey.arc,(Hits.w_match _ _).agrees h,←Real.norm_eq_abs]
  have k := (norm_fst_le ((P j).z s-reference a (quarterMass a) s).2.1).trans
    ((norm_fst_le ((P j).z s-reference a (quarterMass a) s).2).trans
      (norm_snd_le ((P j).z s-reference a (quarterMass a) s)))
  exact lt_of_le_of_lt k e

theorem stress_range {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ s : ℝ, a^2-ε<(P j).arc.w s ∧ (P j).arc.w s<1+ε := by
  filter_upwards [b.close_w i] with j v s
  obtain ⟨t,m,e⟩ := Hits.range_even (P j).w_p (Hits.w_even _ _) s
  rw [e]
  obtain ⟨x,y⟩ := abs_lt.mp (v t m)
  obtain ⟨u,z⟩ := baseline_range b.ratio m
  constructor <;> linarith

end Sequence

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.close_w
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.stress_range
