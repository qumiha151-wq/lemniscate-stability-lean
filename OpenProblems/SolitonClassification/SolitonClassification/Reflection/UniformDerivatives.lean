import SolitonClassification.Reflection.UniformFibers

/-! # Uniform first derivative convergence in operator norm on compact parameter sets -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Z → Path E} {K : Set Z}

theorem fiber_d {z : Z} (a : DifferentiableAt ℝ S z) (n : Index) :
    fderiv ℝ (fun x => fiber n (S x)) z=(fiber n).comp (fderiv ℝ S z) :=
  ((fiber (E:=E) n).hasFDerivAt.comp z a.hasFDerivAt).fderiv

theorem uniform_derivatives [ProperSpace Z] (k : IsCompact K)
    (c : ∀ z∈K, ContDiffAt ℝ ∞ S z) {ε : ℝ} (i : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z∈K,
      ‖fderiv ℝ (fun x => fiber n (S x)) z-fderiv ℝ (fun x => fiber ⊤ (S x)) z‖<ε := by
  have h : ContinuousOn (fderiv ℝ S) K := fun z t =>
    ((c z t).continuousAt_fderiv (by simp)).continuousWithinAt
  let B := Metric.sphere (0:Z) 1
  have l : IsCompact B := isCompact_sphere _ _
  have b : ContinuousOn (fun p : Z × Z => fderiv ℝ S p.1 p.2) (K ×ˢ B) :=
    (h.comp continuous_fst.continuousOn fun _ t => t.1).clm_apply continuous_snd.continuousOn
  have j := uniform_fibers ((k.prod l).image_of_continuousOn b) (show 0<ε/2 by positivity)
  filter_upwards [j] with n a
  intro z m
  rw [fiber_d ((c z m).differentiableAt (by simp)),fiber_d ((c z m).differentiableAt (by simp))]
  apply lt_of_le_of_lt _ (half_lt_self i)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x e
  have u : x∈B := by rw [show B=Metric.sphere (0:Z) 1 from rfl,Metric.mem_sphere,dist_zero_right,e]
  exact (a _ (mem_image_of_mem _ (show (z,x)∈K ×ˢ B from ⟨m,u⟩))).le

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.fiber_d
#print axioms ClosedSimilarity.Limits.Selected.Family.uniform_derivatives
