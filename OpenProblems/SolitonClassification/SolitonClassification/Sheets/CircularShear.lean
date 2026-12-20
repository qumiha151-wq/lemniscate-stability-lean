import SolitonClassification.Sheets.ReturnNeighborhood

/-! # Extend the shear identity to the circular orbit by differentiability in a neighborhood -/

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
theorem all_ratios {σ t : ℝ} {k : ℕ} {F : MapFamily} (h : Sign σ) (i : 0<t)
    (r : ∀ᶠ b in 𝓝 (launch σ t k), ReturnsAt F b) (w : Body) :
    let A := linearPart F (launch σ t k) ⊤
    A (A w-w)=A w-w := by
  by_cases j : t≠1
  · exact square_zero h i j r.self_of_nhds w
  replace j := not_ne_iff.mp j
  subst t
  let f (v : Base) := linearPart F v ⊤ w-w
  have a : ContinuousAt f (launch σ 1 k) :=
    (linear_c r.self_of_nhds.1 (continuousAt_const (y:=w))).sub continuousAt_const
  have c : Tendsto (fun t => launch σ t k) (𝓝[>] 1) (𝓝 (launch σ 1 k)) :=
    (launch_c σ 1 k).continuousWithinAt
  apply tendsto_nhds_unique_of_eventuallyEq
    ((linear_c r.self_of_nhds.1 a).tendsto.comp c) (a.tendsto.comp c)
  filter_upwards [c.eventually r,self_mem_nhdsWithin] with t b y
  exact square_zero h (one_pos.trans y) (ne_of_gt y) b w

theorem shear_seed {σ t : ℝ} (h : Sign σ) (i : 0<t) (k : ℕ) :
    ∃ F, ReturnsAt F (launch σ t k) ∧ ∀ w : Body,
      let A := linearPart F (launch σ t k) ⊤
      A (A w-w)=A w-w := by
  obtain ⟨F,z⟩ := return_near h i k
  exact ⟨F,z.self_of_nhds,all_ratios h i z⟩
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.shear_seed
