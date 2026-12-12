import LengthGrowth.ActualFlow.RowsLine

noncomputable section
namespace LengthGrowth.RotatingFront.Rows

/-- The shifted vertical line in the Fourier convention with frequency 2πξ. -/
def freq (η ξ : ℝ) : ℂ := -(η:ℂ) + (2 * (Real.pi:ℂ) * ξ) * Complex.I

theorem freq_re (η ξ : ℝ) : (freq η ξ).re = -η := by
  simp [freq]

theorem freq_im (η ξ : ℝ) : (freq η ξ).im = 2 * Real.pi * ξ := by
  simp [freq]

theorem freq_continuous (η : ℝ) : Continuous (freq η) := by
  unfold freq
  fun_prop

theorem freq_bound (η ξ : ℝ) :
    ‖(2 * (Real.pi:ℂ) * ξ) * Complex.I‖ ≤ ‖freq η ξ‖ := by
  have eq : (2 * (Real.pi:ℂ) * ξ) * Complex.I =
      ((freq η ξ).im : ℂ) * Complex.I := by
    rw [freq_im]
    push_cast
    rfl
  rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

/-- The same constant controls the jet, the shifted spectral multiplier and
the unshifted time derivative multiplier along the entire Fourier line. -/
theorem frequencies {A : D →L[ℂ] H} {η : ℝ} (h : GoodLine A η) :
    ∃ (S : ℝ → H →L[ℂ] D) (C : ℝ), 0 < C ∧ Continuous S ∧ ∀ ξ : ℝ,
      Inverts (pencil A (freq η ξ)) (S ξ) ∧ ‖S ξ‖ ≤ C ∧
      ‖(freq η ξ) • ((coordL 0).comp (S ξ))‖ ≤ C ∧
      ‖((2 * (Real.pi:ℂ) * ξ) * Complex.I) • ((coordL 0).comp (S ξ))‖ ≤ C := by
  obtain ⟨R,C,hC,hR⟩ := h
  have line (ξ : ℝ) := hR (freq η ξ) (freq_re η ξ)
  refine ⟨R ∘ freq η,C,hC,?_,?_⟩
  · exact continuous_iff_continuousAt.mpr fun ξ =>
      (line ξ).1.continuousAt.comp (freq_continuous η).continuousAt
  intro ξ
  obtain ⟨_,hi,hb⟩ := line ξ
  have mul (w : ℂ) (hw : ‖w‖ ≤ ‖freq η ξ‖) :
      ‖w • ((coordL 0).comp (R (freq η ξ)))‖ ≤ C := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hw.trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _)).trans hb.zero
  exact ⟨hi,hb.full,mul _ le_rfl,mul _ (freq_bound η ξ)⟩

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.frequencies
