import LengthGrowth.ActualFlow.ScaleResidual

/-! Integrable time majorants for squared errors on a linearly growing interval.
At most half the squared exponential decay is spent on its cubic prefactor. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem cubic_decay {L : ℝ} (hL : 0 ≤ L) :
    (1+L)^3 ≤ 192^3 * Real.exp (L/64) := by
  have h : 1+L ≤ 192 * Real.exp (L/192) := by
    linarith [Real.add_one_le_exp (L/192)]
  refine (pow_le_pow_left₀ (by positivity) h 3).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  congr 2
  norm_num
  ring

/-- An explicit majorant with any time decay exponent up to the gap. -/
theorem decay_square_point {ω η R c t : ℝ} (hw : 0 < ω) (hR : 1 ≤ R)
    (hc : c ≤ ω/64-2*η) (ht : 0 ≤ t) :
    let L := R+ω*t
    (1+L) * (Real.exp (η*t) * ((1+L) * Real.exp (-(1/64)*L)))^2 ≤
      192^3 * Real.exp (-(1/64)*R) * Real.exp (-c*t) := by
  let L := R+ω*t
  have hL : 0 ≤ L := (zero_le_one.trans hR).trans
    (le_add_of_nonneg_right (mul_nonneg hw.le ht))
  calc
    _ = (1+L)^3 * Real.exp ((η*t + -(1/64)*L) + (η*t + -(1/64)*L)) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ (192^3 * Real.exp (L/64)) * Real.exp ((η*t + -(1/64)*L) + (η*t + -(1/64)*L)) :=
      mul_le_mul_of_nonneg_right (cubic_decay hL) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      unfold L
      linarith [mul_le_mul_of_nonneg_right hc ht]

private theorem decay_integral {c : ℝ} (hc : 0 < c) (R : ℝ) :
    Integrable (fun t => 192^3 * Real.exp (-(1/64)*R) * Real.exp (-c*t)) half ∧
    (∫ t, 192^3 * Real.exp (-(1/64)*R) * Real.exp (-c*t) ∂half) =
      192^3 / c * Real.exp (-(1/64)*R) := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc),mul_zero,Real.exp_zero]
  ring

theorem decay_square {ω η : ℝ} (hw : 0 < ω) (hw' : ω < 1)
    (he : 0 < η) (he' : η < ω/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ g : ℝ → ℝ, Integrable g half ∧
      (∀ t : ℝ, 0 ≤ t → let L := R+ω*t
        (1+L) * (Real.exp (η*t) * ((1+L) * Real.exp (-(1/64)*L)))^2 ≤ g t) ∧
      (∫ t, g t ∂half) ≤ C * Real.exp (-(1/64)*R) := by
  have hc : 0 < ω/64-2*η := by linarith
  have hC : 1 < 192^3 / (ω/64-2*η) := (lt_div_iff₀ hc).mpr (by linarith)
  refine ⟨_,zero_lt_one.trans hC,fun R hR => ?_⟩
  obtain ⟨hi,heq⟩ := decay_integral hc R
  exact ⟨_,hi,fun _ ht => decay_square_point hw hR le_rfl ht,heq.le⟩

/-- A single nonnegative majorant works simultaneously for all sufficiently
small weights, including arbitrarily small positive admissible spectral weights. -/
theorem decay_square_uniform {ω : ℝ} (hw : 0 < ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ g : ℝ → ℝ, Integrable g half ∧
      (∀ t : ℝ, 0 ≤ g t) ∧
      (∀ η : ℝ, η ≤ ω/256 → ∀ t : ℝ, 0 ≤ t → let L := R+ω*t
        (1+L) * (Real.exp (η*t) * ((1+L) * Real.exp (-(1/64)*L)))^2 ≤ g t) ∧
      (∫ t, g t ∂half) ≤ C * Real.exp (-(1/64)*R) := by
  have hc : 0 < ω/128 := by positivity
  refine ⟨192^3 / (ω/128),by positivity,fun R hR => ?_⟩
  obtain ⟨hi,heq⟩ := decay_integral hc R
  exact ⟨_,hi,fun _ => by positivity,
    fun _ hη _ ht => decay_square_point hw hR (by linarith) ht,heq.le⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.decay_square_point
#print axioms LengthGrowth.RotatingFront.Rows.Join.decay_square
#print axioms LengthGrowth.RotatingFront.Rows.Join.decay_square_uniform
