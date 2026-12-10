import LengthGrowth.ActualFlow.RadialInitialLength

noncomputable section
open Set MeasureTheory Topology
open scoped Interval
namespace LengthGrowth.RadialWiener

/-- Compact time windows admit their own summable envelopes. This suffices
for every regularity hypothesis in the initial-to-length theorem. -/
theorem regular_of_local_envelopes {ι : Type*} (w : ι → ℝ) (wp : ∀ i, 0 ≤ w i)
    (C : ι → ℝ → ℂ) (cc : ∀ i, Continuous (C i))
    (envelope : ∀ a b, a ≤ b → ∃ B : ι → ℝ, Summable B ∧
      ∀ i x, x ∈ Icc a b → w i * ‖C i x‖ ≤ B i) : RegularSeries w C := by
  have summable (t : ℝ) : Summable (fun i => w i*‖C i t‖) := by
    obtain ⟨B,s,bd⟩ := envelope t t le_rfl
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (wp _) (norm_nonneg _))
      (fun i => bd i t ⟨le_rfl,le_rfl⟩) s
  refine ⟨fun i => (cc i).continuousOn,?_,summable,?_⟩
  · apply Continuous.continuousOn
    apply continuous_iff_continuousAt.mpr
    intro t
    let K := Icc (t-1) (t+1)
    obtain ⟨B,s,bd⟩ := envelope (t-1) (t+1) (by linarith)
    have cont : ContinuousOn (seriesMass w C) K := by
      apply continuousOn_tsum (f:=fun i x => w i*‖C i x‖) (u:=B) _ s
      · intro i x hx
        rw [Real.norm_of_nonneg (mul_nonneg (wp _) (norm_nonneg _))]
        exact bd i x hx
      · exact fun i => (continuous_const.mul (cc i).norm).continuousOn
    exact cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · intro a b _ ab
    obtain ⟨B,s,bd⟩ := envelope a b ab
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (wp i)
      (intervalIntegral.integral_nonneg ab (fun _ _ => norm_nonneg _))) _ (s.mul_left (b-a))
    intro i
    have h := intervalIntegral.integral_mono_on (μ:=volume) ab
      ((continuous_const.mul (cc i).norm).intervalIntegrable a b) (intervalIntegrable_const (c:=B i))
      (fun x hx => bd i x hx)
    change (∫ t in a..b,w i*‖C i t‖) ≤ ∫ _ in a..b,B i at h
    rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at h

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.regular_of_local_envelopes
