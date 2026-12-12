import LengthGrowth.ActualFlow.ModeBessel
import LengthGrowth.ActualFlow.ModeLower

/-! Bessel's inequality for the full lower-order term integrated in time.
Only finite sums are interchanged with the time integral. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join.UnitFlow

variable {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem mode_force_bound (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i)
    (hc : ∀ i, Real.cos (ξ i) = 0) (hin : Function.Injective ξ)
    (s T : ℝ) (hs : 0 < s) (ht : s ≤ T) (I : Finset ℕ) :
    (∑ i ∈ I, ∫ t in s..T, (modePair (fixedLower (l t) (W t)) (modeSin (ξ i)))^2) ≤
      (∫ t in s..T, (endNorm 1 (fixedLower (l t) (W t)))^2) / 2 := by
  let Y (i : ℕ) (t : ℝ) := (modePair (fixedLower (l t) (W t)) (modeSin (ξ i)))^2
  have hT := hs.trans_le ht
  have hsub : Ioc s T ⊆ Ioc 0 T := Ioc_subset_Ioc hs.le le_rfl
  have hy : ∀ i ∈ I, Integrable (Y i) (volume.restrict (Ioc s T)) :=
    fun i _ => (h.mode_lower_square_all hT (ξ i)).mono_set hsub
  have hμ : volume.restrict (Ioc s T) ≤ half :=
    Measure.restrict_mono (fun _ hx => hs.trans hx.1) le_rfl
  simp_rw [intervalIntegral.integral_of_le ht]
  rw [← integral_finsetSum I hy, ← integral_div]
  apply integral_mono_ae (integrable_finsetSum I hy)
    (((h.lower_square hT).mono_set hsub).integrable.div_const 2)
  filter_upwards [ae_mono hμ h.lower_mem] with t hm
  exact mode_bessel_sin I ξ (fun i _ => zero_lt_one.trans_le (hx i))
    (fun i _ => hc i) hin.injOn hm

theorem mode_force_sum (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i)
    (hc : ∀ i, Real.cos (ξ i) = 0) (hin : Function.Injective ξ)
    (s T : ℝ) (hs : 0 < s) (ht : s ≤ T) :
    Summable (fun i => ∫ t in s..T,
      (modePair (fixedLower (l t) (W t)) (modeSin (ξ i)))^2) := by
  refine summable_of_sum_le ?_ (h.mode_force_bound ξ hx hc hin s T hs ht)
  intro i
  exact intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)

end LengthGrowth.RotatingFront.Rows.Join.UnitFlow

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_force_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_force_sum

