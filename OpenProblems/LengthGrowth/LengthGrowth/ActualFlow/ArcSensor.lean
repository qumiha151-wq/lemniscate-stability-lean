import LengthGrowth.ActualFlow.GateMain

/-! The position sensor determined by the accumulated phase of a curved arc. -/

noncomputable section
open MeasureTheory Set Real
namespace LengthGrowth.RotatingFront.Rows.Join

def phase (R : ℝ) (k : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in x..R, k r

def weight (R : ℝ) (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  -∫ x in (0:ℝ)..s, sin (phase R k x)

theorem phase_deriv (R : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (x : ℝ) :
    HasDerivAt (phase R k) (-k x) x :=
  intervalIntegral.integral_hasDerivAt_left (hk.intervalIntegrable x R)
    (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt

theorem phase_cont (R : ℝ) {k : ℝ → ℝ} (hk : Continuous k) : Continuous (phase R k) :=
  continuous_iff_continuousAt.mpr fun x => (phase_deriv R hk x).continuousAt

theorem weight_deriv (R : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (x : ℝ) :
    HasDerivAt (weight R k) (-sin (phase R k x)) x := by
  have hc := (Real.continuous_sin.comp (phase_cont R hk))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg

theorem weight_cont (R : ℝ) {k : ℝ → ℝ} (hk : Continuous k) : Continuous (weight R k) :=
  continuous_iff_continuousAt.mpr fun x => (weight_deriv R hk x).continuousAt

theorem weight_identity (R : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (x y : ℝ) :
    weight R k y + cos (phase R k y) - (weight R k x + cos (phase R k x)) =
      ∫ t in x..y, (k t - 1) * sin (phase R k t) := by
  have d (t : ℝ) : HasDerivAt (fun r => weight R k r + cos (phase R k r))
      ((k t - 1) * sin (phase R k t)) t := by
    convert! (weight_deriv R hk t).add (phase_deriv R hk t).cos using 1
    ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
    (((hk.sub continuous_const).mul (Real.continuous_sin.comp (phase_cont R hk))).intervalIntegrable x y)).symm

theorem weight_bound {R : ℝ} {k : ℝ → ℝ} (hk : Continuous k)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    |weight R k x| ≤ 2 + ∫ t in (0:ℝ)..R, |k t - 1| := by
  have c : Continuous (fun t => k t - 1) := hk.sub continuous_const
  have he : |weight R k x + cos (phase R k x) - (weight R k 0 + cos (phase R k 0))| ≤
      ∫ t in (0:ℝ)..R, |k t - 1| := by
    rw [weight_identity R hk 0 x]
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (c.abs.intervalIntegrable 0 R))
    apply intervalIntegral.integral_mono_on hx.1
      ((c.mul (Real.continuous_sin.comp (phase_cont R hk))).abs.intervalIntegrable 0 x) (c.abs.intervalIntegrable 0 x)
    intro t _
    change |(k t - 1) * sin (phase R k t)| ≤ |k t - 1|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hz : weight R k 0 = 0 := by simp [weight]
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp (abs_cos_le_one (phase R k x))
  have h₃ := abs_le.mp (abs_cos_le_one (phase R k 0))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem weight_circle {R : ℝ} {k : ℝ → ℝ} (hk : Continuous k)
    (hflat : ∀ x ∈ Icc (R/2) R, k x = 1) {x : ℝ} (hx : x ∈ Icc (R/2) R) :
    weight R k x = weight R k R + 1 - cos (R-x) := by
  have hl (r : ℝ) (hr : r ∈ uIcc x R) : k r = 1 := by
    rw [uIcc_of_le hx.2] at hr
    exact hflat _ ⟨hx.1.trans hr.1, hr.2⟩
  have hp : phase R k x = R-x := by
    rw [phase, intervalIntegral.integral_congr (g := fun _ => 1) hl,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have he : (∫ t in x..R, (k t - 1) * sin (phase R k t)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := R) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [hl t ht, sub_self, zero_mul]
  have e := weight_identity R hk x R
  have hR : phase R k R = 0 := intervalIntegral.integral_same
  rw [hp, hR, cos_zero, he] at e
  linarith

theorem weight_sensor {R M : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ} (hk : Continuous k)
    (hflat : ∀ x ∈ Icc (R/2) R, k x = 1)
    (hM : (∫ x in (0:ℝ)..R, |k x-1|) ≤ M) :
    ∃ C : ℝ, Sensor R (2+M) C (weight R k) := by
  refine ⟨weight R k R + 1, weight_cont R hk, ?_, ?_⟩
  · exact fun _ hx => (weight_bound hk hx).trans (add_le_add_right hM 2)
  · exact fun _ hx => weight_circle hk hflat ⟨hx.1, by linarith [hx.2]⟩

#print axioms phase_cont
#print axioms weight_cont
#print axioms weight_identity
#print axioms weight_bound
#print axioms weight_circle
#print axioms weight_sensor

end LengthGrowth.RotatingFront.Rows.Join
