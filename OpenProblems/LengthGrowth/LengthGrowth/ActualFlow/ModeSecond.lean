import LengthGrowth.ActualFlow.ModeGain
import LengthGrowth.ActualFlow.ModeGroup
import LengthGrowth.ActualFlow.ModeFluxBound

/-! The first full gain. A jointly continuous second spatial derivative
exists at all positive times, with the correct one-sided values. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

variable {a : ℝ}

theorem UnitFlow.mode_first_bound (h : UnitFlow R ω l W Q) (ha : 0 < a) (ht : a ≤ T) :
    modeBandBound l W (a/2) T 1 := by
  obtain ⟨C,hC,hb⟩ := h.mode_flux_bound T (ha.trans_le ht)
  refine ⟨C,hC,?_⟩
  have hμ : volume.restrict (Ioc (a/2) T) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioc_left (by positivity)) le_rfl
  filter_upwards [ae_mono hμ hb] with t h' N hn I hi
  have hp := zero_lt_one.trans_le hn
  exact (h' N hn I (fun i he => (hi i he).2)).trans_eq (by field_simp)

theorem UnitFlow.mode_second_bound (h : UnitFlow R ω l W Q) (ha : 0 < a) (ht : a ≤ T) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ n, ∀ t ∈ Icc a T, modeShellSum W 2 n t ≤ B n :=
  h.mode_gain_sum (by positivity : 0 < a/2) (by linarith) ht 1 (h.mode_first_bound ha ht)

def modeSecondPiece (W : ℝ → Fin 5 → ℝ → ℝ) (n : ℕ) (t z : ℝ) :=
  ∑ i ∈ modeShell (2^n), -2*(mode_freq i ^ 2 * modeCoeffs W t i)*Real.sin (mode_freq i*z)

def modeSecond (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  ∑' n, modeSecondPiece W n t z

theorem UnitFlow.mode_second_cont (h : UnitFlow R ω l W Q) (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry (modeSecond W)) (Icc a T ×ˢ (univ : Set ℝ)) := by
  obtain ⟨B,hB,hb⟩ := h.mode_second_bound ha ht
  have hc (i : ℕ) : Continuous (fun p : ℝ × ℝ => modeCoeffs W p.1 i) :=
    (modePair_cont (f := fun t => W t 0) h.weak.c₀ (modeSin_cont (mode_freq i))).comp
      continuous_fst
  apply continuousOn_tsum (f := fun n => Function.uncurry (modeSecondPiece W n)) _
    (hB.mul_left 2)
  · intro n p hp
    refine (norm_sum_le (modeShell (2^n)) (fun i =>
      -2*(mode_freq i ^ 2 * modeCoeffs W p.1 i)*Real.sin (mode_freq i*p.2))).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hb n p.1 hp.1) (by norm_num : (0:ℝ) ≤ 2)))
    unfold modeShellSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · intro n
    apply Continuous.continuousOn
    unfold Function.uncurry modeSecondPiece
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (continuous_const.mul (hc i))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))

theorem UnitFlow.mode_second (h : UnitFlow R ω l W Q) {t : ℝ} (ht : 0 < t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (W t 1) (modeSecond W t z) (Icc 0 1) z := by
  obtain ⟨B,hB,hb⟩ := h.mode_second_bound ht le_rfl
  have hh : Summable (fun n => modeShellSum W 2 n t) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun n => hb n t ⟨le_rfl,le_rfl⟩) hB
  have hd := mode_group_deriv (c := modeCoeffs W t) (h.mode_absolute ht).2 hh z
  have he := (h.mode_recover ht).2
  exact hd.hasDerivWithinAt.congr (fun _ hx => he hx) (he hz)

theorem mode_second_zero (W : ℝ → Fin 5 → ℝ → ℝ) (t : ℝ) : modeSecond W t 0 = 0 := by
  simp [modeSecond,modeSecondPiece]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_second
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_second_cont
