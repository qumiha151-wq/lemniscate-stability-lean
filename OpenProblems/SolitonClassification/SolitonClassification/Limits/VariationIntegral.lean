import SolitonClassification.Limits.VariationUpper

/-! # Recovering variation from the derivative for Lipschitz real functions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem integral_le_variation {f : ℝ → ℝ} (h : LocallyBoundedVariationOn f univ)
    {a b : ℝ} (l : a≤b) :
    (∫ t in a..b, |deriv f t|) ≤ variationOnFromTo f univ a b := by
  let V := variationOnFromTo f univ a
  have m : Monotone V := monotoneOn_univ.mp (variationOnFromTo.monotoneOn h (mem_univ a))
  have u : Monotone (V+f) :=
    monotoneOn_univ.mp (variationOnFromTo.add_self_monotoneOn h (mem_univ a))
  have v : Monotone (V-f) :=
    monotoneOn_univ.mp (variationOnFromTo.sub_self_monotoneOn h (mem_univ a))
  have k : (fun x => |deriv f x|) ≤ᵐ[volume] deriv V := by
    filter_upwards [m.ae_differentiableAt,h.ae_differentiableAt] with x i j
    have r := u.deriv_nonneg (x:=x)
    have t := v.deriv_nonneg (x:=x)
    rw [deriv_add i j] at r
    rw [deriv_sub i j] at t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e := m.monotoneOn (uIcc a b)
  have q := e.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (m l))] at q
  have j : BoundedVariationOn f (uIcc a b) := by
    simpa only [univ_inter,uIcc_of_le l] using h a b (mem_univ a) (mem_univ b)
  refine (intervalIntegral.integral_mono_ae l j.intervalIntegrable_deriv.abs
    e.intervalIntegrable_deriv k).trans (q.2.trans ?_)
  unfold V
  rw [variationOnFromTo.self,sub_zero]

theorem variation_integral {f : ℝ → ℝ} {C : NNReal} (h : LipschitzWith C f)
    {a b : ℝ} (l : a≤b) :
    variationOnFromTo f univ a b = ∫ t in a..b, |deriv f t| :=
  le_antisymm (variation_le_integral h l)
    (integral_le_variation (h.locallyBoundedVariationOn univ) l)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.integral_le_variation
#print axioms ClosedSimilarity.Limits.variation_integral
