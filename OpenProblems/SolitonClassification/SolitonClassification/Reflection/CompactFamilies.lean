import SolitonClassification.Reflection.UniformDerivatives

/-! # A common parameter neighborhood with uniform convergence in value and derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Z → Path E} {a : Z}

theorem compact_family (h : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ S z) :
    ∃ r : ℝ, 0<r ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ z∈Metric.closedBall a r,
        ‖fiber n (S z)-fiber ⊤ (S z)‖<ε ∧
        ‖fderiv ℝ (fun x => fiber n (S x)) z-fderiv ℝ (fun x => fiber ⊤ (S x)) z‖<ε := by
  obtain ⟨r,i,k⟩ := Metric.mem_nhds_iff.mp h
  have m : 0<r/2 := by positivity
  have g : ∀ z∈Metric.closedBall a (r/2), ContDiffAt ℝ ∞ S z :=
    fun _ j => k (Metric.closedBall_subset_ball (half_lt_self i) j)
  have c := isCompact_closedBall a (r/2)
  have v := c.image_of_continuousOn (f:=S) (fun z b =>
    (g z b).continuousAt.continuousWithinAt)
  refine ⟨_,m,fun ε j => ?_⟩
  filter_upwards [uniform_fibers v j,uniform_derivatives c g j] with n l u
  exact fun z e => ⟨l _ (mem_image_of_mem _ e),u z e⟩

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.compact_family
