import LengthGrowth.ActualFlow.JoinInitial

/-! Solve for the corrected source before constructing the curve.
No extension of the equation to arbitrary tuples of unrelated spatial
and temporal derivatives is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

abbrev Targets := ℝ × ℝ

theorem block (B : Forcing →L[ℝ] Targets) (F : Targets →L[ℝ] Forcing)
    (hs : ‖F‖ * ‖B‖ ≤ 1/2) :
    ∃ T : (Forcing × Targets) →L[ℝ] (Forcing × Targets), ∀ g h,
      (T (g,h)).1 + F (T (g,h)).2 = g ∧ B (T (g,h)).1 + (T (g,h)).2 = h ∧
      ‖(T (g,h)).1‖ ≤ 2*‖g‖ + 2*‖F‖*‖h‖ ∧
      ‖(T (g,h)).2‖ ≤ 2*‖h‖ + 2*‖B‖*‖g‖ := by
  have hn : ‖-(F.comp B)‖ ≤ 1/2 := by
    rw [norm_neg]
    exact (F.opNorm_comp_le B).trans hs
  obtain ⟨S,hS,hL,_⟩ := correct _ hn
  let H := ContinuousLinearMap.snd ℝ Forcing Targets
  let P := S.comp (ContinuousLinearMap.fst ℝ Forcing Targets - F.comp H)
  refine ⟨P.prod (H - B.comp P),fun g h => ?_⟩
  let f := S (g - F h)
  have he : f + -(F (B f)) = g - F h := hL _
  have hf : ‖f‖ ≤ 2 * ‖g‖ + 2*‖F‖*‖h‖ := by
    refine (S.le_of_opNorm_le hS _).trans ?_
    linarith only [norm_sub_le g (F h),F.le_opNorm h]
  change f + F (h - B f) = g ∧ B f + (h - B f) = h ∧ ‖f‖ ≤ _ ∧ ‖h - B f‖ ≤ _
  refine ⟨?_,by abel,hf,?_⟩
  · rw [map_sub,← sub_add_cancel g (F h)]
    rw [show g - F h = f + -(F (B f)) from he.symm]
    abel
  · refine (norm_sub_le h _).trans ((add_le_add le_rfl (B.le_opNorm f)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg B),
      mul_le_mul_of_nonneg_right hs (norm_nonneg h)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.block
