import SolitonClassification.Limits.WindowSubset

/-! # Transport both sign changes across a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem crossing_back {f : ℝ → ℝ} {x u : ℝ} (p : Function.Periodic f u)
    (i : x+u∈crossings f) : x∈crossings f := by
  have a : Tendsto (fun t => t+u) (𝓝[<] x) (𝓝[<] (x+u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const u)),
        (show ∀ᶠ t in 𝓝[<] x, t<x from self_mem_nhdsWithin).mono fun _ h =>
          add_lt_add_left h _⟩
  have b : Tendsto (fun t => t+u) (𝓝[>] x) (𝓝[>] (x+u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const u)),
        (show ∀ᶠ t in 𝓝[>] x, x<t from self_mem_nhdsWithin).mono fun _ h =>
          add_lt_add_left h _⟩
  refine ⟨(p x).symm.trans i.1,?_⟩
  rcases i.2 with ⟨j,k⟩|⟨j,k⟩
  · left;simpa only [p _] using And.intro (a.eventually j) (b.eventually k)
  right;simpa only [p _] using And.intro (a.eventually j) (b.eventually k)

theorem crossing_period {f : ℝ → ℝ} {u : ℝ} (p : Function.Periodic f u) :
    Function.Periodic (crossings f) u := by
  intro x
  refine propext ⟨crossing_back p,fun h => crossing_back (x:=x+u) p.neg ?_⟩
  rwa [add_neg_cancel_right]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.crossing_period
