import SolitonClassification.Reflection.ReflectedSequence

/-! # Global reflected families at a half turn and at equal rational turns -/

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

theorem half_family : ∃ P : ℕ → Journey, Sequence target P ∧
    ∀ᶠ j in atTop, (P j).turn=π := by
  obtain ⟨u,H,Z,r,h⟩ := right_angle
  obtain ⟨P,s,w⟩ := r.sequence
  refine ⟨P,s,?_⟩
  filter_upwards [w,h] with j k b
  rw [k,rotation,b];ring

theorem twin_family {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ (a b : ℝ) (P Q : ℕ → Journey), a≠b ∧ Sequence a P ∧ Sequence b Q ∧
      ∀ᶠ j in atTop, (P j).turn=(Q j).turn ∧
        RationalTurn (P j).turn (turns d j) (copies d j) := by
  obtain ⟨_,a,b,_,_,_,_,_,_,n,p,q,h⟩ := two_rational i
  obtain ⟨P,s,w⟩ := p.sequence
  obtain ⟨Q,r,y⟩ := q.sequence
  refine ⟨a,b,P,Q,n,s,r,?_⟩
  filter_upwards [w,y,h] with j e f g
  rw [e,f]
  exact ⟨g.2.1,g.1⟩

namespace Sequence
variable {a : ℝ} {P : ℕ → Journey} (b : Sequence a P)
include b

theorem epsilon : Tendsto (fun j => (P j).ε) atTop (𝓝 0) := by
  apply (b.height.div_atTop span_large).congr'
  filter_upwards [b.index] with j e
  rw [Journey.ε,small,e]

theorem large : Tendsto (fun j => (P j).R) atTop atTop := by
  have h := tendsto_nhdsWithin_iff.mpr
    ⟨b.epsilon,Eventually.of_forall fun j => (P j).ep⟩
  have k := tendsto_inv_nhdsGT_zero.comp h
  simpa only [Journey.R,one_div] using! Real.tendsto_sqrt_atTop.comp k

end Sequence

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.half_family
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.twin_family
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.large
