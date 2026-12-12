import LengthGrowth.ActualFlow.ArcSmall

/-! A length-independent bound on the nonlinear position remainder
gives a fixed admissible radius in the weighted input magnitude. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

def waveRadius (H A : ℝ) := radius A / H

theorem waveRadius_pos {H A : ℝ} (hH : 1 ≤ H) (hA : 0 < A) : 0 < waveRadius H A :=
  div_pos (radius_pos hA) (zero_lt_one.trans_le hH)

theorem wave_error {R H A : ℝ} (hH : 1 ≤ H) (hA : 0 < A) {E : Input → ℝ} (h₀ : E 0 = 0)
    (hs : ∀ I J, |E I - E J| ≤ H * (A*magnitude R I + A*magnitude R J) *
      (A*magnitude R (I-J))) : SmallError R (waveRadius H A) E := by
  refine ⟨h₀, fun I J hi hj => ?_⟩
  have hp := zero_lt_one.trans_le hH
  have hn := magnitude_nonneg R (I-J)
  let δ := 2 * waveRadius H A
  have h : A*magnitude R I + A*magnitude R J ≤ A*δ + A*δ :=
    add_le_add (mul_le_mul_of_nonneg_left hi hA.le) (mul_le_mul_of_nonneg_left hj hA.le)
  calc
    _ ≤ _ := hs I J
    _ ≤ H * (A*δ + A*δ) * (A*magnitude R (I-J)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le) (by positivity)
    _ = (1/2) * magnitude R (I-J) := by unfold δ waveRadius radius; field_simp; ring

theorem uniform_position {R H A : ℝ} {k : ℝ → ℝ} (hR : 1 ≤ R) (hk : Continuous k)
    (hH : 1 ≤ H) (hA : 0 < A)
    (hdiff : ∀ f g, IntervalIntegrable f volume 0 R → IntervalIntegrable g volume 0 R →
      |remainder R k f - remainder R k g| ≤ H * (massNorm R f + massNorm R g) * massNorm R (f-g))
    (f : Input → ℝ → ℝ) (hf : ∀ I, IntervalIntegrable (f I) volume 0 R)
    (hb : ∀ I, massNorm R (f I) ≤ A * magnitude R I)
    (hd : ∀ I J, massNorm R (f I - f J) ≤ A * magnitude R (I-J)) :
    SmallError R (waveRadius H A) (fun I => remainder R k (f I)) := by
  apply wave_error hH hA
  · have h₀ : massNorm R (f 0) = 0 :=
      le_antisymm (by simpa [magnitude] using hb 0) (mass_nonneg hR _)
    have e := remainder_sq hR hk (hf 0)
    rw [h₀, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at e
    exact abs_nonpos_iff.mp e
  · intro I J
    have hn := zero_le_one.trans hH
    have hz := mul_nonneg hn (add_nonneg (mass_nonneg hR (f I)) (mass_nonneg hR (f J)))
    exact (hdiff (f I) (f J) (hf I) (hf J)).trans
      ((mul_le_mul_of_nonneg_left (hd I J) hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hb I) (hb J)) hn)
          (mul_nonneg hA.le (magnitude_nonneg _ _))))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.waveRadius_pos
#print axioms LengthGrowth.RotatingFront.Rows.Join.wave_error
#print axioms LengthGrowth.RotatingFront.Rows.Join.uniform_position

