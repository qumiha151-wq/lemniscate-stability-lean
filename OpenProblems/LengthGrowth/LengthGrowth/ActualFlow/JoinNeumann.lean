import LengthGrowth.ActualFlow.RowsPositive
import LengthGrowth.ActualFlow.ShortDrift

/-! Inversion of the real-linear residual on the positive-time forcing space. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

theorem correct (E : Forcing →L[ℝ] Forcing) (hE : ‖E‖ ≤ 1/2) :
    ∃ S : Forcing →L[ℝ] Forcing, ‖S‖ ≤ 2 ∧ (∀ f, S f + E (S f) = f) ∧
      (∀ f, S (f + E f) = f) := by
  obtain ⟨S,h₁,h₂,_⟩ := Drift.forcing_inverse E (hE.trans (by norm_num))
  have right (f : Forcing) : S f + E (S f) = f := DFunLike.congr_fun h₁ f
  refine ⟨S,?_,right,fun f => DFunLike.congr_fun h₂ f⟩
  apply S.opNorm_le_bound (by norm_num)
  intro f
  have h : ‖S f‖ ≤ ‖f‖ + ‖E (S f)‖ := by
    calc
      _ = ‖f - E (S f)‖ := by rw [← eq_sub_iff_add_eq.mpr (right f)]
      _ ≤ _ := norm_sub_le _ _
  linarith only [h,E.le_of_opNorm_le hE (S f)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.correct
