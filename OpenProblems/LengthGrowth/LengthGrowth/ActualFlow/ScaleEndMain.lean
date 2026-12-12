import LengthGrowth.ActualFlow.ScaleDrift
import LengthGrowth.ActualFlow.ScaleEndSigned
import LengthGrowth.ActualFlow.ScaleSource

/-! Estimates for the actual length velocity at fixed dilation. The same
constant works on all intervals of length at least two, without further
hypotheses on the reference curvature or its derivative. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem lengthRate_diff {a : Profile} (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b : ℝ}, 2 ≤ L → |b| ≤ 1/2 → ∀ {u v w z : ℝ → ℝ},
      ContinuousOn u (Icc 0 L) → ContinuousOn w (Icc 0 L) →
      MemLp v 2 (endMeasure L) → MemLp z 2 (endMeasure L) →
      (∀ᵐ x ∂endMeasure L, HasDerivAt u (v x) x) →
      (∀ᵐ x ∂endMeasure L, HasDerivAt w (z x) x) →
      HasDerivAt u 0 L → HasDerivAt w 0 L →
      (∀ᵐ x ∂endMeasure L, |u x| ≤ 1 ∧ |w x| ≤ 1) →
      |lengthRate a L b u - lengthRate a L b w| ≤ endCoeff D *
        ((Real.sqrt L + endNorm L v + endNorm L z) *
          (endNorm L (u-w) + endNorm L (v-z))) := by
  obtain ⟨D,hD,hj⟩ := truncated_jet_compare h
  refine ⟨D,hD,?_⟩
  intro L b hL hb u v w z cu cw hv hz du dw eu ew ha
  have h₁ : 1 ≤ L := by linarith
  have hs : 1 ≤ stretch L b * L := by
    rw [stretch_mul h₁]
    linarith [(abs_le.mp hb).1]
  have bounds : ∀ᵐ x ∂endMeasure L,
      |truncated a (stretch L b * L) (stretch L b * x)| ≤ D ∧
      |deriv (truncated a (stretch L b * L)) (stretch L b * x)| ≤ D ∧
      |u x| ≤ 1 ∧ |w x| ≤ 1 := by
    filter_upwards [ha,ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := L))] with x hx hi
    have hx' := mul_nonneg (stretch_pos h₁ hb).le hi.1.le
    refine ⟨?_,?_,hx⟩
    · simpa only [iteratedDeriv_zero] using (hj _ hs 0 (by decide) _ hx').1
    · simpa only [iteratedDeriv_one] using (hj _ hs 1 (by decide) _ hx').1
  have e := velocity_endpoint_diff a (zero_le_one.trans h₁)
    (stretch_ge h₁ hb) (stretch_le h₁ hb) hs hD.le cu cw hv hz du dw eu ew bounds
  dsimp only at e
  rw [stretch_mul h₁] at e
  rw [lengthRate,lengthRate,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm,
    driftEnd,driftEnd,restore_eq,restore_eq]
  exact e

theorem lengthRate_lip {a : Profile} (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b : ℝ}, 2 ≤ L → |b| ≤ 1/2 → ∀ {u v w z : ℝ → ℝ},
      ContinuousOn u (Icc 0 L) → ContinuousOn w (Icc 0 L) →
      MemLp v 2 (endMeasure L) → MemLp z 2 (endMeasure L) →
      (∀ᵐ x ∂endMeasure L, HasDerivAt u (v x) x) →
      (∀ᵐ x ∂endMeasure L, HasDerivAt w (z x) x) →
      HasDerivAt u 0 L → HasDerivAt w 0 L →
      (∀ᵐ x ∂endMeasure L, |u x| ≤ 1 ∧ |w x| ≤ 1) →
      |lengthRate a L b u - lengthRate a L b w| ≤ D *
        ((Real.sqrt L + endNorm L v + endNorm L z) *
          (endNorm L (u-w) + endNorm L (v-z))) := by
  obtain ⟨D,hD,hd⟩ := lengthRate_diff h
  exact ⟨endCoeff D,by unfold endCoeff; positivity,hd⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.lengthRate_diff
#print axioms LengthGrowth.RotatingFront.Rows.Join.lengthRate_lip
