import Migration.Carrier.Ordinary.WoundLength

/-! # Pointwise and integral bounds on the lifted phase -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


def allowance (m : ℝ) (f : ℝ → ℝ) := 1 + 8 * jetEn 1 (angle m f) + 2*m^4

theorem full_le (m : ℝ) (f : ℝ → ℝ) :
    jetEn 1 (angle m f) ≤ allowance m f := by
  unfold allowance
  linarith only [jetEn_nonneg 1 (angle m f),show 0 ≤ m^4 by positivity]

theorem point_sq (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (he : allowance m f ≤ B) (hx : x ∈ Icc 0 period) :
    (iteratedDeriv 1 (angle m f) x)^2 ≤ B + jetEn 2 (angle m f) := by
  unfold allowance at he
  have u := slope_young m c p hx (show (1:ℝ) ≤ 2 by norm_num)
  linarith only [he,u,jetEn_nonneg 1 (angle m f),show 0 ≤ m^4 by positivity]

private theorem add_pow_four (a b : ℝ) : (a+b)^4 ≤ 8*(a^4 + b^4) := by
  have n : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) n 2,sq_nonneg (a^2-b^2)]

theorem point_four (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (he : allowance m f ≤ B) (hx : x ∈ Icc 0 period) :
    (iteratedDeriv 1 (angle m f) x)^4 ≤ 4*B*(1+jetEn 2 (angle m f)) := by
  have e : jetEn 2 (angle m f) = jetEn 2 f := higher_energy m c 0
  have z := first_jet_fourth c p x hx
  rw [iteratedDeriv_one] at z
  rw [e,iteratedDeriv_one,angle_d m (c.differentiable (by simp))]
  unfold allowance at he
  have g := jetEn_nonneg 1 (angle m f)
  have v := jetEn_nonneg 2 f
  have b : 0 ≤ m^4 := by positivity
  have i : 8 * jetEn 1 f ≤ B := by linarith only [rest_le m c p,b,he]
  linarith only [add_pow_four (deriv f x) m,z,mul_le_mul_of_nonneg_right i v,g,he]

end

/-! ## Controlling the mean-free primitive from a pointwise bound -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


private theorem abs_part {g : ℝ → ℝ} (cg : Continuous g)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y| ≤ ∫ y in (0:ℝ)..period, |g y| := by
  exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun y => abs_nonneg (g y)) (cg.abs.intervalIntegrable ..))

private theorem average_bound {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : ∀ x ∈ Icc (0:ℝ) period, |g x| ≤ B) :
    |AngleRecovery.average g| ≤ B := by
  have r := (intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := g) PhysicalModes.period_pos.le).trans
    (intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => B)
      PhysicalModes.period_pos.le (cg.abs.intervalIntegrable ..) intervalIntegrable_const bound)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at r
  rw [AngleRecovery.average,abs_div,abs_of_pos PhysicalModes.period_pos,div_le_iff₀ PhysicalModes.period_pos]
  exact r

private theorem centered_part {g : ℝ → ℝ} (cg : Continuous g) {B : ℝ}
    (bound : (∫ y in (0:ℝ)..period, |g y|) ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |∫ y in (0:ℝ)..x, g y - AngleRecovery.average g| ≤ 2*B := by
  have av : |AngleRecovery.average g| ≤ B/period := by
    rw [AngleRecovery.average, abs_div, abs_of_pos PhysicalModes.period_pos]
    exact div_le_div_of_nonneg_right
      ((intervalIntegral.abs_integral_le_integral_abs PhysicalModes.period_pos.le).trans bound) PhysicalModes.period_pos.le
  have aux : |x * AngleRecovery.average g| ≤ B := by
    rw [abs_mul,abs_of_nonneg hx.1]
    calc
      _ ≤ period*(B/period) := mul_le_mul hx.2 av (abs_nonneg _) PhysicalModes.period_pos.le
      _ = B := mul_div_cancel₀ _ PhysicalModes.period_pos.ne'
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
    {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B)
    (bound : ∀ x ∈ Icc 0 period, (iteratedDeriv 1 f x)^2 ≤ B + jetEn 2 f) :
    (∫ x in (0:ℝ)..period, |AngleRecovery.stress f x|) ≤ 2*B^2*(1+jetEn 2 f) := by
  let c := (B+jetEn 2 f)/2
  have st := continuous_stress (sm.of_le (by decide))
  have s₁ : Continuous (fun x => (iteratedDeriv 2 f x)^2) := (smooth_jet sm 2).pow 2
  have s₂ : Continuous (fun x => c*(iteratedDeriv 1 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 1).pow 2)
  have h (x : ℝ) (hx : x ∈ Icc 0 period) :
      |AngleRecovery.stress f x| ≤ (iteratedDeriv 2 f x)^2 + c*(iteratedDeriv 1 f x)^2 := by
    have y := bound x hx
    unfold AngleRecovery.stress c
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right y (sq_nonneg (iteratedDeriv 1 f x))]
  have q := intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
    (st.abs.intervalIntegrable ..) ((s₁.add s₂).intervalIntegrable ..) h
  simp only [Pi.add_apply] at q
  rw [intervalIntegral.integral_add (s₁.intervalIntegrable ..) (s₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at q
  exact q.trans (stress_arithmetic hb he (jetEn_nonneg 2 f))

theorem centered_stress_bound {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B)
    (bound : ∀ x ∈ Icc 0 period, (iteratedDeriv 1 f x)^2 ≤ B + jetEn 2 f)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |integralStress f x - AngleRecovery.average (integralStress f)| ≤ 8*B^2*(1+jetEn 2 f) := by
  have cp := integralStress_cont sm
  have b (z : ℝ) (hz : z ∈ Icc 0 period) : |integralStress f z| ≤ 2*(2*B^2*(1+jetEn 2 f)) :=
    centered_part (continuous_stress (sm.of_le (by decide)))
      (stress_integral_bound sm hb he bound) z hz
  apply (abs_sub ..).trans
  linarith only [b x hx,average_bound cp b]

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.point_sq
#print axioms MigrationGeometry.Carrier.Ordinary.point_four
#print axioms MigrationGeometry.Carrier.Ordinary.centered_stress_bound
