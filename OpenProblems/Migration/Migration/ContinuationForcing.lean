import Migration.ContinuationForcingPrimitive

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 900000

private theorem point_forcing {v w p B Y : ℝ} (hv : v^4 ≤ 4*B*Y)
    (hp : |p| ≤ 8*B^2*(1+Y)) :
    (-(5/2)*v^2*w + v*p)^2 ≤ 50*B*Y*w^2 + (128*B^4*(1+Y)^2)*v^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hs
  have a := mul_le_mul_of_nonneg_right hv (sq_nonneg w)
  have b := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  nlinarith only [a,b,sq_nonneg (-(5/2)*v^2*w - v*p)]

private theorem total_forcing {B Y K : ℝ} (hb : 1 ≤ B) (hy : 0 ≤ Y) (hk : K ≤ B) :
    50*B*Y*Y + 128*B^4*(1+Y)^2*K ≤ 256*B^5*(1+Y)^2 := by
  have b : 0 ≤ B := zero_le_one.trans hb
  have bb : B ≤ B^5 := le_self_pow₀ hb (by decide)
  have yy : Y^2 ≤ (1+Y)^2 := by gcongr; linarith
  calc
    _ = 50*B*Y^2 + 128*B^4*(1+Y)^2*K := by ring
    _ ≤ 50*B^5*(1+Y)^2 + 128*B^4*(1+Y)^2*B := by gcongr
    _ = 178*B^5*(1+Y)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- For a periodic phase with bounded first-derivative energy the nonlinear
term has at most quadratic growth in the second-derivative energy. -/
theorem nonlinear_energy {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {B : ℝ} (hb : 1 ≤ B) (he : jetEn 1 f ≤ B) :
    (∫ x in (0:ℝ)..period, (phaseNonlin f x)^2) ≤ 256 * B^5 * (1 + jetEn 2 f)^2 := by
  let Y := jetEn 2 f
  let a := 50*B*Y
  let b := 128*B^4*(1+Y)^2
  have hy : 0 ≤ Y := jetEn_nonneg 2 f
  have u : Continuous (fun x => a*(iteratedDeriv 2 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 2).pow 2)
  have v : Continuous (fun x => b*(iteratedDeriv 1 f x)^2) :=
    continuous_const.mul ((smooth_jet sm 1).pow 2)
  have point (x : ℝ) (hx : x ∈ Icc 0 period) :
      (phaseNonlin f x)^2 ≤ a*(iteratedDeriv 2 f x)^2 + b*(iteratedDeriv 1 f x)^2 := by
    have ht : (iteratedDeriv 1 f x)^4 ≤ 4*B*Y :=
      (first_jet_fourth sm per x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) hy)
    exact point_forcing ht (centered_stress_bound sm per hb he x hx)
  have r := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (((phaseNonlin_cont sm).pow 2).intervalIntegrable ..) ((u.add v).intervalIntegrable ..) point
  simp only [Pi.add_apply] at r
  rw [intervalIntegral.integral_add (u.intervalIntegrable ..) (v.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at r
  exact r.trans (total_forcing hb hy he)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.nonlinear_energy
