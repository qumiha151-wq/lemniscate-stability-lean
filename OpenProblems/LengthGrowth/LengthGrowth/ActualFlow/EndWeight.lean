import LengthGrowth.ActualFlow.EndTail

/-! Uniform time budgets for the square-root growth of the moving interval.
The explicit bound also controls the integral of the absolute value. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {ω η R P : ℝ}

private theorem root_growth (hw : 0 < ω) (hR : 1 ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (lengthAt R ω t) + 2 ≤ Real.sqrt R * (3 + ω*t) := by
  have hs : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hp := mul_nonneg hw.le ht
  have h := mul_le_mul_of_nonneg_right hs hp
  rw [lengthAt, max_eq_left ht]
  have h₁ : Real.sqrt (R + ω*t) ≤ Real.sqrt R + ω*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (zero_le_one.trans hR)]
    linarith [sq_nonneg (ω*t)]
  linarith

private theorem growth_exp (hw : 0 < ω) (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    3 + ω*t ≤ (3 + ω/(η/2)) * Real.exp ((η/2)*t) := by
  have h := Real.add_one_le_exp ((η/2)*t)
  have h₁ : 1 ≤ Real.exp ((η/2)*t) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : ω*t ≤ ω/(η/2) * Real.exp ((η/2)*t) := by
    rw [show ω*t = ω/(η/2) * ((η/2)*t) by field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem end_weight_abs (hw : 0 < ω) (hη : 0 < η)
    (hR : 1 ≤ R) (hP : 0 ≤ P) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f half)
    (hb : ∀ᵐ t ∂half, |f t| ≤ (Real.sqrt (lengthAt R ω t) + 2) * (P * Real.exp (-η*t))) :
    Integrable f half ∧
      (∫ t, |f t| ∂half) ≤ (3 + ω/(η/2))/(η/2) * Real.sqrt R * P := by
  let A := (3 + ω/(η/2)) * Real.sqrt R * P
  have hn : -(η/2) < 0 := by linarith
  have hg : Integrable (fun t => A * Real.exp (-(η/2)*t)) half :=
    (integrableOn_exp_mul_Ioi hn 0).const_mul A
  have hm : ∀ᵐ t ∂half, |f t| ≤ A * Real.exp (-(η/2)*t) := by
    filter_upwards [hb, half_pos] with t ht hp
    refine ht.trans ?_
    have he := (root_growth hw hR hp.le).trans
      (mul_le_mul_of_nonneg_left (growth_exp hw hη hp.le) (Real.sqrt_nonneg R))
    refine (mul_le_mul_of_nonneg_right he (show 0 ≤ P * Real.exp (-η*t) by positivity)).trans_eq ?_
    unfold A
    rw [show -(η/2)*t = (η/2)*t + -η*t by ring, Real.exp_add]
    ring
  have hi : Integrable f half := hg.mono' hf (by simpa only [Real.norm_eq_abs] using hm)
  refine ⟨hi, (integral_mono_ae hi.abs hg hm).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
  unfold A
  ring

theorem end_weight {ω η : ℝ} (hw : 0 < ω) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ P : ℝ, 0 ≤ P → P ≤ 1 →
      ∀ f : ℝ → ℝ, AEStronglyMeasurable f half →
        (∀ᵐ t ∂half, |f t| ≤ (Real.sqrt (lengthAt R ω t) + 2) * (P * Real.exp (-η*t))) →
        Integrable f half ∧ (∫ t, f t ∂half) ≤ C * Real.sqrt R * P := by
  refine ⟨(3 + ω/(η/2))/(η/2), by positivity, ?_⟩
  intro R hR P hP _ f hf hb
  obtain ⟨hi, hu⟩ := end_weight_abs hw hη hR hP hf hb
  exact ⟨hi, (integral_mono hi hi.abs (fun _ => le_abs_self _)).trans hu⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_weight_abs
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_weight
