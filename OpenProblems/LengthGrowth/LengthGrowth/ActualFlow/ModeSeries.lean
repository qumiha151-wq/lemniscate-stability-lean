import LengthGrowth.ActualFlow.ModeInitial
import LengthGrowth.ActualFlow.ModeBessel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Synthesis for the mixed sine basis. The factor two in the series
cancels the squared norm of each spatial mode on the unit interval. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

def modeSeries (c : ℕ → ℝ) (z : ℝ) := ∑' i, 2*c i * Real.sin (mode_freq i*z)

variable {c : ℕ → ℝ}

private theorem term_bound {b : ℝ} (hb : |b| ≤ 1) (a : ℝ) :
    ‖2*a*b‖ ≤ 2*|a| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) hb

theorem mode_series_summable (hc : Summable (fun i => |c i|)) (z : ℝ) :
    Summable (fun i => 2*c i * Real.sin (mode_freq i*z)) :=
  Summable.of_norm_bounded (hc.mul_left 2) (fun _ => term_bound (Real.abs_sin_le_one _) _)

theorem mode_series_cont (hc : Summable (fun i => |c i|)) :
    Continuous (modeSeries c) :=
  continuous_tsum (f := fun i z => 2*c i * Real.sin (mode_freq i*z))
    (by intro; fun_prop) (hc.mul_left 2) (fun _ _ => term_bound (Real.abs_sin_le_one _) _)

theorem mode_series_pair (hc : Summable (fun i => |c i|)) (j : ℕ) :
    modePair (modeSeries c) (fun z => Real.sin (mode_freq j*z)) = c j := by
  let F := fun (i : ℕ) (z : ℝ) => 2*c i * Real.sin (mode_freq i*z) * Real.sin (mode_freq j*z)
  have hs : HasSum (fun i => ∫ z, F i z ∂endMeasure 1)
      (modePair (modeSeries c) (fun z => Real.sin (mode_freq j*z))) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (F := F) (μ := endMeasure 1)
      (f := fun z => modeSeries c z * Real.sin (mode_freq j*z))
      (fun i _ => 2 * |c i|)
    · exact fun i => (show Continuous (F i) by unfold F; fun_prop).aestronglyMeasurable
    · intro i
      filter_upwards with z
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖Real.sin (mode_freq j*z)‖ ≤ 1 by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans
          (term_bound (Real.abs_sin_le_one _) _)
    · exact Eventually.of_forall fun _ => hc.mul_left 2
    · exact integrable_const _
    · exact Eventually.of_forall fun z =>
        (mode_series_summable hc z).hasSum.mul_right (Real.sin (mode_freq j*z))
  have he (i : ℕ) : (∫ z, F i z ∂endMeasure 1) = if i = j then c j else 0 := by
    have hi := (mode_orthogonal (zero_lt_one.trans_le (mode_freq_ge i))
      (zero_lt_one.trans_le (mode_freq_ge j)) (mode_freq_cos i) (mode_freq_cos j)).1
    unfold modePair at hi
    unfold F endMeasure
    simp_rw [mul_assoc (2 * c i)]
    rw [integral_const_mul,hi]
    simp only [mode_freq_injective.eq_iff]
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  rw [← hs.tsum_eq]
  simp_rw [he]
  simp

theorem mode_series_deriv (h₁ : Summable (fun i => |mode_freq i * c i|)) (z : ℝ) :
    HasDerivAt (modeSeries c) (∑' i, 2*(mode_freq i*c i)*Real.cos (mode_freq i*z)) z := by
  refine hasDerivAt_tsum (g := fun i x => 2*c i * Real.sin (mode_freq i*x))
    (g' := fun i x => 2*(mode_freq i*c i)*Real.cos (mode_freq i*x)) (y₀ := (0:ℝ))
    (h₁.mul_left 2) ?_ (fun _ _ => term_bound (Real.abs_cos_le_one _) _) ?_ z
  · intro i x
    apply (((hasDerivAt_id' x).const_mul (mode_freq i)).sin.const_mul (2*c i)).congr_deriv
    ring
  · simp

#print axioms mode_series_summable
#print axioms mode_series_cont
#print axioms mode_series_pair
#print axioms mode_series_deriv

end LengthGrowth.RotatingFront.Rows.Join
