import LengthGrowth.ActualFlow.ReadSpeed
import LengthGrowth.ActualFlow.ReadBudget

/-! A common weighted time estimate for quadratic source envelopes.
Half of the spare exponential decay absorbs growth of the interval. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

variable {w η R P : ℝ}

def envelopeCost (w η : ℝ) : ℝ := (3 + w/(η/2)) * Real.sqrt (η⁻¹)

theorem envelopeCost_pos (hw : 0 < w) (hη : 0 < η) : 0 < envelopeCost w η := by
  unfold envelopeCost
  positivity

theorem envelope_budget_weighted (hw : 0 < w) (hη : 0 < η)
    (hR : 1 ≤ R) (hP : 0 ≤ P) {f : ℝ → ℝ → ℝ}
    (hf : ∀ᵐ t ∂half, Real.exp (η*t) * endNorm (lengthAt R w t) (f t) ≤
      P * (1 + Real.sqrt (lengthAt R w t)) * Real.exp (-η*t)) :
    sourceBudget R w η f (envelopeCost w η * Real.sqrt R * P) := by
  let A := (3 + w/(η/2)) * (Real.sqrt R * P)
  have hn := neg_lt_zero.mpr hη
  refine ⟨fun t => A^2 * Real.exp (-η*t),
    (integrableOn_exp_mul_Ioi hn 0).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,Real.exp_zero]
    apply le_of_eq
    simp only [A,envelopeCost,mul_pow,Real.sq_sqrt (inv_nonneg.mpr hη.le)]
    ring
  filter_upwards [hf,half_pos] with t ht hp
  have hs := ReadFamily.speed_weight hw (by positivity : 0 < η/2) hR hp.le hP
  have hr : (1 + Real.sqrt (lengthAt R w t)) * (P * Real.exp (-(η/2)*t)) ≤ A :=
    (mul_le_mul_of_nonneg_right (by linarith :
      1 + Real.sqrt (lengthAt R w t) ≤ Real.sqrt (lengthAt R w t) + 2)
      (by positivity : 0 ≤ P * Real.exp (-(η/2)*t))).trans hs
  have he : -η*t = -(η/2)*t + -(η/2)*t := by ring
  have hx : Real.exp (η*t) * endNorm (lengthAt R w t) (f t) ≤
      A * Real.exp (-(η/2)*t) := by
    refine ht.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le))
    rw [he,Real.exp_add]
    ring
  refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (endNorm_nonneg _ _)) hx 2).trans_eq ?_
  rw [mul_pow,he,Real.exp_add,sq (Real.exp _)]

theorem envelope_budget (hw : 0 < w) (hη : 0 < η)
    (hR : 1 ≤ R) (hP : 0 ≤ P) {f : ℝ → ℝ → ℝ}
    (hf : ∀ᵐ t ∂half, endNorm (lengthAt R w t) (f t) ≤
      P * (1 + Real.sqrt (lengthAt R w t)) * Real.exp (-(2*η)*t)) :
    sourceBudget R w η f (envelopeCost w η * Real.sqrt R * P) := by
  apply envelope_budget_weighted hw hη hR hP
  filter_upwards [hf] with t ht
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos (η*t)).le).trans_eq ?_
  rw [show -η*t = η*t + -(2*η)*t by ring,Real.exp_add]
  ring

theorem read_envelope (hw : 0 < w) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ R : ℝ, 1 ≤ R → ∀ P : ℝ, 0 ≤ P → ∀ f : ℝ → ℝ → ℝ,
      (∀ᵐ t ∂half, endNorm (lengthAt R w t) (f t) ≤
        P * (1 + Real.sqrt (lengthAt R w t)) * Real.exp (-(2*η)*t)) →
      sourceBudget R w η f (H * Real.sqrt R * P) :=
  ⟨_,envelopeCost_pos hw hη,fun _ hR _ hP _ hf => envelope_budget hw hη hR hP hf⟩

#print axioms envelope_budget_weighted
#print axioms envelope_budget
#print axioms read_envelope
end LengthGrowth.RotatingFront.Rows.Join
