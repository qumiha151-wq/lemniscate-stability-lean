import LengthGrowth.ActualFlow.RowsDomain
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite-dimensional approximation in the target Hilbert space. A single
subspace is chosen using the image of the closed unit ball. -/

open Set

noncomputable section

namespace LengthGrowth.RotatingFront.Rows

/-- The projection onto the span of a finite ε-net gives an operator-norm
approximation, with the inclusion as its last factor. -/
theorem small_remainder_of_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℂ F) (_ : FiniteDimensional ℂ V) (N : E →L[ℂ] V),
      ‖K - V.subtypeL.comp N‖ ≤ ε := by
  have hc : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hK 1
  obtain ⟨S, _, hS, cover⟩ := hc.finite_cover_balls hε
  let V := Submodule.span ℂ S
  have hV : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hS
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  refine ⟨V, hV, V.orthogonalProjectionOnto.comp K,
    ContinuousLinearMap.opNorm_le_of_unit_norm hε.le ?_⟩
  intro x hx
  have hx' : K x ∈ closure (K '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover hx')
  have hyV : y ∈ V := Submodule.subset_span hy
  change ‖K x - V.starProjection (K x)‖ ≤ ε
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range fun z : V => ‖K x - (z : F)‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  apply (ciInf_le hb (⟨y, hyV⟩ : V)).trans
  simpa only [dist_eq_norm] using (Metric.mem_ball.mp hxy).le

/-- Fixed error budget for compact maps out of the half-line graph domain. -/
theorem small_remainder (K : D →L[ℂ] H) (hK : IsCompactOperator K) :
    ∃ (V : Submodule ℂ H) (_ : FiniteDimensional ℂ V)
      (U : V →L[ℂ] H) (N : D →L[ℂ] V), ‖K - U.comp N‖ ≤ 1 / 600 := by
  obtain ⟨V, hV, N, hN⟩ := small_remainder_of_pos K hK (by norm_num : (0 : ℝ) < 1 / 600)
  exact ⟨V, hV, V.subtypeL, N, hN⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.small_remainder

