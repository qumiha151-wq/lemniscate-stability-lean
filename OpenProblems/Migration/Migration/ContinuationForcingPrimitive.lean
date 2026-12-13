import Migration.ContinuationForcingJet

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 900000

private theorem abs_part {g : ℝ → ℝ} (cg : Continuous g)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y| ≤ ∫ y in (0:ℝ)..period, |g y| := by
  exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun y => abs_nonneg (g y)) (cg.abs.intervalIntegrable ..))

private theorem average_bound {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : ∀ x ∈ Icc (0:ℝ) period, |g x| ≤ B) :
    |average g| ≤ B := by
  have r := (intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := g) period_pos.le).trans
    (intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => B)
      period_pos.le (cg.abs.intervalIntegrable ..) intervalIntegrable_const bound)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at r
  rw [average,abs_div,abs_of_pos period_pos,div_le_iff₀ period_pos]
  exact r

private theorem centered_part {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : (∫ y in (0:ℝ)..period, |g y|) ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y - average g| ≤ 2*B := by
  have av : |average g| ≤ B/period := by
    rw [average, abs_div, abs_of_pos period_pos]
    exact div_le_div_of_nonneg_right
      ((intervalIntegral.abs_integral_le_integral_abs period_pos.le).trans bound) period_pos.le
  have aux : |x * average g| ≤ B := by
    rw [abs_mul,abs_of_nonneg hx.1]
    calc
      _ ≤ period*(B/period) := mul_le_mul hx.2 av (abs_nonneg _) period_pos.le
      _ = B := mul_div_cancel₀ _ period_pos.ne'
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  apply (abs_sub ..).trans
  linarith only [(abs_part cg x hx).trans bound,aux]

private theorem stress_arithmetic {K B Y : ℝ} (hb : 1 ≤ B) (he : K ≤ B) (hy : 0 ≤ Y) :
    Y + (B+Y)/2*K ≤ 2*B^2*(1+Y) := by
  have b : 0 ≤ B := by linarith
  have c := mul_le_mul_of_nonneg_left he (show 0 ≤ (B+Y)/2 by positivity)
  have d : B ≤ B^2 := by nlinarith
  have e : 1 ≤ B^2 := hb.trans d
  nlinarith only [c,hy,mul_le_mul_of_nonneg_right d hy,mul_le_mul_of_nonneg_right e hy,e]

theorem stress_integral_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B) :
    (∫ x in (0:ℝ)..period, |stress f x|) ≤ 2*B^2*(1+jetEn 2 f) := by
  let c := (B+jetEn 2 f)/2
  have st := continuous_stress (sm.of_le (by decide))
  have s₁ : Continuous (fun x => (iteratedDeriv 2 f x)^2) := (smooth_jet sm 2).pow 2
  have s₂ : Continuous (fun x => c*(iteratedDeriv 1 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 1).pow 2)
  have h (x : ℝ) (hx : x ∈ Icc 0 period) :
      |stress f x| ≤ (iteratedDeriv 2 f x)^2 + c*(iteratedDeriv 1 f x)^2 := by
    have y : (iteratedDeriv 1 f x)^2 ≤ B + jetEn 2 f := by
      simpa only [one_mul,one_pow] using (first_jet_young sm per x hx 1 zero_le_one).trans
        (by simpa only [one_pow,one_mul] using add_le_add_left he (jetEn 2 f))
    unfold stress c
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right y (sq_nonneg (iteratedDeriv 1 f x))]
  have q := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (st.abs.intervalIntegrable ..) ((s₁.add s₂).intervalIntegrable ..) h
  simp only [Pi.add_apply] at q
  rw [intervalIntegral.integral_add (s₁.intervalIntegrable ..) (s₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at q
  exact q.trans (stress_arithmetic hb he (jetEn_nonneg 2 f))

theorem centered_stress_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |integralStress f x - average (integralStress f)| ≤ 8*B^2*(1+jetEn 2 f) := by
  have cp := integralStress_cont sm
  have b (z : ℝ) (hz : z ∈ Icc 0 period) : |integralStress f z| ≤ 2*(2*B^2*(1+jetEn 2 f)) :=
    centered_part (continuous_stress (sm.of_le (by decide)))
      (stress_integral_bound sm per hb he) z hz
  apply (abs_sub ..).trans
  linarith only [b x hx,average_bound cp b]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.centered_stress_bound
