import LengthGrowth.ActualFlow.GateObserve
import LengthGrowth.ActualFlow.CorrectorJoint

/-! The two calibrated columns correct the initial observations by a
prescribed pair of real numbers. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 750000

def startFn (R ω C : ℝ) (w v : ℝ → ℝ) (u : Fin 3 → H) (z : ℝ × ℝ) (x : ℝ) : ℝ :=
  (u 0 x).re + z.1 * fast w R ω 0 x + (z.2 - C*z.1) * transported v R ω 0 x

private theorem obs_add {R : ℝ} {c f g : ℝ → ℝ} (hc : Continuous c)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    observables R c (fun x => f x + g x) = observables R c f + observables R c g := by
  unfold observables
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_add
    (hf.continuousOn_mul hc.continuousOn) (hg.continuousOn_mul hc.continuousOn)]
  rfl

private theorem obs_smul (R : ℝ) (c : ℝ → ℝ) (r : ℝ) (f : ℝ → ℝ) :
    observables R c (fun x => r * f x) = r • observables R c f := by
  unfold observables
  simp_rw [mul_left_comm (c _) r]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

theorem measured {R M ω C : ℝ} (hR : 1 ≤ R) (c : ℝ → ℝ) (hc : Continuous c)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc 0 R, |c x| ≤ M)
    (w v : ℝ → ℝ) (hw : ContDiff ℝ 4 w) (hv : ContDiff ℝ 4 v)
    (h₀ : observables R c (fast w R ω 0) = (1,C))
    (h₁ : observables R c (transported v R ω 0) = (0,1)) :
    ∃ B : (Fin 3 → H) →L[ℝ] ℝ × ℝ, ‖B‖ ≤ (1+M) * Real.sqrt R ∧
      ∀ u z, observables R c (startFn R ω C w v u z) = B u + z := by
  obtain ⟨B, hn, he⟩ := gate_observe hR c hc hM hb
  refine ⟨B, hn, fun u z => ?_⟩
  have hx := (interval_L2 (Lp.memLp (u 0)) le_rfl (zero_le_one.trans hR)).1
  have hu : IntervalIntegrable (fun x => (u 0 x).re) volume 0 R := ⟨hx.1.re, hx.2.re⟩
  have hf : Continuous (fast w R ω 0) := continuous_const.mul
    (hw.continuous.comp (continuous_const.sub continuous_id))
  have hg : Continuous (transported v R ω 0) := continuous_const.mul
    (hv.continuous.comp (continuous_const.sub continuous_id))
  have h₀' := (hf.intervalIntegrable (μ := volume) 0 R).const_mul z.1
  have h₁' := (hg.intervalIntegrable (μ := volume) 0 R).const_mul (z.2 - C*z.1)
  have hB : observables R c (fun x => (u 0 x).re) = B u := (he u).symm
  unfold startFn
  rw [obs_add hc (hu.add h₀') h₁', obs_add hc hu h₀', hB, obs_smul, obs_smul, h₀, h₁]
  ext <;> simp
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.measured

