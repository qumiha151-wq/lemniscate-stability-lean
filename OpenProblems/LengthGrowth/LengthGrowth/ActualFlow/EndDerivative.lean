import LengthGrowth.ActualFlow.EndVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The clamped Volterra primitive is locally absolutely continuous. Its
derivative agrees almost everywhere with the given velocity on positive
time, and its limit is the total signed displacement. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

variable {b p : ℝ → ℝ}

private theorem clamped_primitive
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s) :
    b = fun t => ∫ s in (0:ℝ)..t, (Ioi (0:ℝ)).indicator p s := by
  funext t
  rw [he]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => (indicator_of_mem hs.1 _).symm
  · rw [max_eq_right ht, intervalIntegral.integral_same, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le ht]
    have hz : (∫ s in Ioc t 0, (Ioi (0:ℝ)).indicator p s) = ∫ _s in Ioc t 0, (0:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hs =>
        indicator_of_notMem (not_lt.mpr hs.2) _
    rw [hz, integral_zero, neg_zero]

theorem end_absolute (hp : Integrable p half)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s) (T : ℝ) :
    AbsolutelyContinuousOnInterval b 0 T := by
  have h : Integrable ((Ioi (0:ℝ)).indicator p) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hp
  rw [clamped_primitive he]
  exact (h.intervalIntegrable (a := 0) (b := T)).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc

theorem end_derivative (hp : Integrable p half)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s) :
    ∀ᵐ t ∂half, HasDerivAt b (p t) t := by
  have h : Integrable ((Ioi (0:ℝ)).indicator p) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hp
  rw [clamped_primitive he]
  filter_upwards [half_pos, ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral h.locallyIntegrable)]
    with t ht hder
  specialize hder 0
  rwa [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)] at hder

theorem end_tendsto (hp : Integrable p half)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s) :
    Tendsto b atTop (𝓝 (∫ s, p s ∂half)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0
    (show IntegrableOn p (Ioi 0) volume from hp) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [id_eq, max_eq_left ht] using (he t).symm

theorem end_limit (hp : Integrable p half)
    (he : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), p s) :
    ∃ B : ℝ, Tendsto b atTop (𝓝 B) :=
  ⟨_, end_tendsto hp he⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_absolute
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_derivative
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_tendsto
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_limit
