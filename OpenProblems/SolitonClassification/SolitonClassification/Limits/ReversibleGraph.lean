import SolitonClassification.Limits.CycleImplicit

/-! # Local uniqueness of the analytic graph enforces reversibility -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem rev_zero : rev 0=0 := by simp [rev]

theorem symmetric_graph (q : ℝ) :
    ∃ f : ℝ × ℝ → Box, AnalyticAt ℝ f (0,q) ∧ f (0,q)=base q ∧
      (∀ᶠ y in 𝓝 q, f (0,y)=base y) ∧
      ∀ᶠ p in 𝓝 ((0,q) : ℝ × ℝ), residual (p,f p)=0 ∧ rev (f p)=f p := by
  obtain ⟨f,i,j,k,l⟩ := path_graph q
  refine ⟨f,i,j,?_,?_⟩
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually k] with y e
    change residual ((0,y),f (0,y))=0 at e
    rw [residual_zero,sub_eq_zero] at e
    exact e
  have v : Tendsto (fun p => rev (f p)) (𝓝 ((0,q) : ℝ × ℝ)) (𝓝 (base q)) := by
    simpa only [Function.comp_def,j,rev_base] using
      ((rev_c.tendsto _).comp i.continuousAt)
  filter_upwards [k,(tendsto_id.prodMk_nhds v).eventually l] with p e b
  refine ⟨e,(b.mp ?_).symm⟩
  change residual ((p.1,p.2),rev (f p))=0
  rw [residual_rev,Prod.mk.eta,e,rev_zero]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.symmetric_graph
