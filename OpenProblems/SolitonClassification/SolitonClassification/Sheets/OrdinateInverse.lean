import SolitonClassification.Sheets.FlatDeterminant

/-! # Solve the ordinate equation continuously on a compact interval -/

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

namespace LocalArc

theorem solve_ordinate {l r : ℝ} {I : Set ℝ} {F G : ℝ → ℝ}
    (c : Continuous F) (d : Continuous G) (m : StrictMonoOn G (Icc l r))
    (h : l≤r) (e : ∀ x∈I, F x∈Icc (G l) (G r)) :
    ∃ b : ℝ → ℝ, ContinuousOn b I ∧ ∀ x∈I, b x∈Icc l r ∧ G (b x)=F x := by
  let J := Icc l r
  let b := fun x => Function.invFunOn G J (F x)
  have y (x : ℝ) (k : x∈I) : b x∈J ∧ G (b x)=F x := by
    have u := intermediate_value_Icc h d.continuousOn (e x k)
    exact ⟨Function.invFunOn_mem u,Function.invFunOn_eq u⟩
  refine ⟨b,continuousOn_iff_continuous_domRestrict.mpr ?_,y⟩
  let B : I → J := fun x => ⟨b x,(y x x.property).1⟩
  have w : Continuous B := by
    have g : Continuous (J.domRestrict G) := continuousOn_iff_continuous_domRestrict.mp d.continuousOn
    have w := g.isClosedEmbedding (injOn_iff_injective.mp m.injOn)
    rw [w.isEmbedding.continuous_iff]
    have e' : J.domRestrict G ∘ B=I.domRestrict F := funext fun x => (y x x.property).2
    rw [e']
    exact continuousOn_iff_continuous_domRestrict.mp c.continuousOn
  exact continuous_subtype_val.comp w

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.solve_ordinate
