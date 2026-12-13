import Migration.ContinuationData

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 800000

/-- A pointwise oscillation bound by the total variation of a primitive. -/
private theorem osc_bound {g d : ℝ → ℝ}
    (hd : ∀ y, HasDerivAt g (d y) y) (cd : Continuous d)
    {x z : ℝ} (hx : x ∈ Icc 0 period) (hz : z ∈ Icc 0 period) :
    |g x - g z| ≤ ∫ y in (0:ℝ)..period, |d y| := by
  have mono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ period) :
      |g t - g s| ≤ ∫ y in (0:ℝ)..period, |d y| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hd y) (cd.intervalIntegrable s t)]
    exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
      (intervalIntegral.integral_mono_interval hs hst ht
        (Filter.Eventually.of_forall fun y => abs_nonneg (d y)) (cd.abs.intervalIntegrable ..))
  rcases le_total z x with h|h
  · exact mono z x hz.1 h hx.2
  · rw [abs_sub_comm]
    exact mono x z hx.1 h hz.2

theorem first_jet_young {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (x : ℝ) (hx : x ∈ Icc 0 period)
    (a : ℝ) (ha : 0 ≤ a) :
    a * (iteratedDeriv 1 f x)^2 ≤ a^2 * jetEn 1 f + jetEn 2 f := by
  let v := iteratedDeriv 1 f
  let w := iteratedDeriv 2 f
  have cv : Continuous v := smooth_jet sm 1
  have cw : Continuous w := smooth_jet sm 2
  have edge : f 0 = f period := by simpa using (per 0).symm
  obtain ⟨z,hz,hz0⟩ := exists_hasDerivAt_eq_zero period_pos sm.continuous.continuousOn edge
    (fun y _ => show HasDerivAt f (v y) y by
      simpa only [iteratedDeriv_zero] using diff_jet sm 0 y)
  let d := fun y => 2 * (a * v y) * w y
  have cd : Continuous d := by unfold d; fun_prop
  have hd (y : ℝ) : HasDerivAt (fun r => a * v r ^ 2) (d y) y := by
    have dv : HasDerivAt v (w y) y := diff_jet sm 1 y
    apply ((dv.pow 2).const_mul a).congr_deriv
    unfold d
    ring
  have h := osc_bound hd cd hx ⟨hz.1.le,hz.2.le⟩
  rw [hz0,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    abs_of_nonneg (mul_nonneg ha (sq_nonneg _))] at h
  have h₁ : Continuous (fun y => a^2 * v y ^ 2) := by fun_prop
  have h₂ : Continuous (fun y => w y ^ 2) := by fun_prop
  have point (y : ℝ) (_ : y ∈ Icc 0 period) :
      |d y| ≤ a^2 * v y ^ 2 + w y ^ 2 := by
    unfold d
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (a*v y + w y)],
      by nlinarith only [sq_nonneg (a*v y - w y)]⟩
  have hm := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (cd.abs.intervalIntegrable ..) ((h₁.add h₂).intervalIntegrable ..) point
  simp only [Pi.add_apply] at hm
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at hm
  exact h.trans hm

private theorem young_opt {x K Y : ℝ} (hk : 0 ≤ K) (hy : 0 ≤ Y)
    (h : ∀ a : ℝ, 0 ≤ a → a*x^2 ≤ a^2*K + Y) : x^4 ≤ 4*K*Y := by
  rcases hk.eq_or_lt with hk|hk
  · subst K
    by_cases hx : x = 0
    · simp [hx]
    have q := h ((Y+1)/x^2) (by positivity)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hx),mul_zero] at q
    linarith
  · have q := h (x^2/(2*K)) (by positivity)
    field_simp at q
    linarith

/-- Periodicity supplies a zero of the first derivative. -/
theorem first_jet_fourth {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (x : ℝ) (hx : x ∈ Icc 0 period) :
    (iteratedDeriv 1 f x)^4 ≤ 4 * jetEn 1 f * jetEn 2 f :=
  young_opt (jetEn_nonneg 1 f) (jetEn_nonneg 2 f) (first_jet_young sm per x hx)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.first_jet_fourth
