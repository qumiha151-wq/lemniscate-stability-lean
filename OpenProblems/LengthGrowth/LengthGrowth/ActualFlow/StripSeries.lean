import LengthGrowth.ActualFlow.StripSeriesBase
import LengthGrowth.ActualFlow.StripLower
import LengthGrowth.ActualFlow.ModeGain
import LengthGrowth.ActualFlow.ModeRecovery

/-! Transfer the shell estimates to the actual curvature and its slope,
including the closed spatial endpoints at every time of the strip. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join
open StripSeries

variable {a T R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

private theorem strip_sine_recover (h : UnitFlow R ω l W Q) {t : ℝ} (ht : 0 < t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    series true (modeCoeffs W) t z = W t 0 z :=
  (mode_group_hasSum (mode_series_summable (c := modeCoeffs W t)
    (h.mode_absolute ht).1 z)).tsum_eq.trans ((h.mode_recover ht).1 hz).symm

private theorem strip_cosine_recover (h : UnitFlow R ω l W Q) {t : ℝ} (ht : 0 < t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    series false (nextCoeff true (modeCoeffs W)) t z = W t 1 z := by
  have hc : Summable (fun i => 2*(mode_freq i * modeCoeffs W t i)*Real.cos (mode_freq i*z)) := by
    apply Summable.of_norm_bounded ((h.mode_absolute ht).2.mul_left 2)
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  exact (mode_group_hasSum hc).tsum_eq.trans ((h.mode_recover ht).2 hz).symm

theorem UnitFlow.strip_series_plus (h : UnitFlow R ω l W Q) (ha : 0 < a) (n : ℕ)
    (H : ∃ B : ℕ → ℝ, Summable B ∧
      ∀ k, ∀ t ∈ Icc a T, modeShellSum W (n+1) k t ≤ B k) :
    Strip a T (n+1) true false (fun t => W t 0) ∧
    Strip a T n false true (fun t => W t 1) := by
  obtain ⟨B,hB,hb⟩ := H
  have hs : Bound a T (n+1) (modeCoeffs W) B :=
    ⟨fun i => modePair_cont (f := fun t => W t 0) h.weak.c₀ (modeSin_cont (mode_freq i)),
      hB,hb⟩
  refine ⟨(hs.strip true).congr ?_,((hs.step true).strip false).congr ?_⟩
  · exact fun _ ht _ hz => strip_sine_recover h (ha.trans_le ht.1) hz
  · exact fun _ ht _ hz => strip_cosine_recover h (ha.trans_le ht.1) hz

theorem UnitFlow.strip_series (h : UnitFlow R ω l W Q) (ha : 0 < a) (_ht : a ≤ T) (n : ℕ)
    (H : ∃ B : ℕ → ℝ, Summable B ∧
      ∀ k, ∀ t ∈ Icc a T, modeShellSum W (n+1) k t ≤ B k) :
    Strip a T n true false (fun t => W t 0) ∧
    Strip a T n false true (fun t => W t 1) := by
  obtain ⟨hu,hv⟩ := h.strip_series_plus ha n H
  exact ⟨hu.down,hv⟩

#print axioms UnitFlow.strip_series_plus
#print axioms UnitFlow.strip_series

end LengthGrowth.RotatingFront.Rows.Join
