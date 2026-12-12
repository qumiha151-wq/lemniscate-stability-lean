import LengthGrowth.ActualFlow.CorrectorEnvelope
import LengthGrowth.ActualFlow.CorrectorBump
import LengthGrowth.ActualFlow.CorrectorTransport
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

structure Normalized (R M : ℝ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 4 w
  outside : ∀ y : ℝ, y < R/4 ∨ R/2 < y → w =ᶠ[𝓝 y] 0
  mass : (∫ y in (0:ℝ)..R, w y) = 0
  response : ∀ C : ℝ, (∫ y in (0:ℝ)..R, (C-Real.cos y)*w y) = 1
  size : ∀ y : ℝ, ∀ n : ℕ, n ≤ 4 → |iteratedDeriv n w y| ≤ M*R⁻¹
  error : ∀ y : ℝ, |residual w y| ≤ M*(R⁻¹)^2

/-- The same normalized cutoff works on every initial interval. -/
theorem exists_normalized :
    ∃ (ζ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ R : ℝ, 1 ≤ R → Normalized R M (mode (window ζ R⁻¹)) := by
  obtain ⟨ζ,m,hζ,hm,hs,hi,hb⟩ := exists_cutoff
  refine ⟨ζ,96*m,by positivity,fun R hR => ?_⟩
  have hp : 0 < R := by linarith
  have hq := inv_pos.mpr hp
  have hl := inv_le_one_of_one_le₀ hR
  obtain ⟨ha,hb',e⟩ := parts (window_smooth hζ R⁻¹)
  have cal := exact_calibration hζ hs hi hq
  rw [inv_inv] at cal
  have est := mode_estimates hζ hb hq hl
  refine ⟨?_,?_,cal.1,cal.2,fun y => (est y).1,fun y => ?_⟩
  · rw [e]
    unfold wave
    fun_prop
  · intro y hy
    apply mode_support hs
    rw [inv_mul_eq_div]
    exact hy.imp (fun k => (div_lt_iff₀ hp).mpr (by linarith))
      (fun k => (lt_div_iff₀ hp).mpr (by linarith))
  · exact (est y).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg _))

theorem drift_bound {w : ℝ → ℝ} {R M : ℝ} (h : Normalized R M w)
    {speed g : ℝ} (hg : |speed + g| ≤ R⁻¹) (t x : ℝ) :
    |movingError w R speed g t x| ≤ Real.exp (-t/2)*(2*M*(R⁻¹)^2) := by
  rw [transport _ h.smooth,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let y := R + speed*t-x
  have hd : |deriv w y| ≤ M*R⁻¹ := by
    simpa only [iteratedDeriv_one] using h.size y 1 (by decide)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hr : 0 ≤ R⁻¹ := (abs_nonneg _).trans hg
  exact (add_le_add (h.error y) (mul_le_mul hg hd (abs_nonneg _) hr)).trans_eq (by ring)

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.exists_normalized
#print axioms LengthGrowth.RotatingFront.Corrector.drift_bound
