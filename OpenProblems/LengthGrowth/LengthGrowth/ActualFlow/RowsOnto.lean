import LengthGrowth.ActualFlow.RowsDomain
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A lower bound makes the range closed. The orthogonal complement tests
density, giving a bounded two-sided inverse on the whole complex L² space. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

theorem onto_of_bound (L : D →L[ℂ] H) (hL : ∀ d, ‖d‖ ≤ 60 * ‖L d‖)
    (hd : ∀ f : H, (∀ d : D, inner ℂ (L d) f = 0) → f = 0) :
    ∃ R : H →L[ℂ] D, L.comp R = ContinuousLinearMap.id ℂ H ∧
      R.comp L = ContinuousLinearMap.id ℂ D := by
  have ha := L.antilipschitz_of_bound (K := 60) (by simpa using hL)
  have hc : IsClosed (L.range : Set H) := ha.isClosed_range L.uniformContinuous
  have ht : L.range.topologicalClosure = ⊤ := by
    apply L.range.topologicalClosure_eq_top_iff.mpr
    apply eq_bot_iff.mpr
    intro f hf
    exact hd f fun d => hf (L d) ⟨d, rfl⟩
  rw [hc.submodule_topologicalClosure_eq] at ht
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr ha.injective) ht
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun f => e.apply_symm_apply f
  · exact ContinuousLinearMap.ext fun d => e.symm_apply_apply d

theorem inverse_bound (L : D →L[ℂ] H) (hL : ∀ d, ‖d‖ ≤ 60 * ‖L d‖)
    (R : H →L[ℂ] D) (hR : L.comp R = ContinuousLinearMap.id ℂ H) :
    ‖R‖ ≤ 60 := by
  apply R.opNorm_le_bound (by norm_num)
  intro f
  have eq : L (R f) = f := DFunLike.congr_fun hR f
  exact (hL (R f)).trans_eq (by rw [eq])

#print axioms onto_of_bound
#print axioms inverse_bound

end LengthGrowth.RotatingFront.Rows
