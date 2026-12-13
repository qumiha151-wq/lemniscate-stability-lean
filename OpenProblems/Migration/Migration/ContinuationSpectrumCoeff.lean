import Migration.ContinuationRealData
import Migration.ContinuationForcing

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 900000

def forcingCost (K : ℝ) := (1/period)*(period + 256*K^5*(1+K)^2)

def spectrumCost (K h : ℝ) := h*forcingCost K + 2*forcingCost K*(∑' n : ℤ, 1/(n:ℝ)^2)

theorem forcingCost_nonneg {K : ℝ} (hk : 1 ≤ K) : 0 ≤ forcingCost K := by
  have k0 := zero_le_one.trans hk
  have p := period_pos
  unfold forcingCost
  positivity

theorem spectrumCost_nonneg {K h : ℝ} (hk : 1 ≤ K) (hh : 0 ≤ h) :
    0 ≤ spectrumCost K h := by
  have f := forcingCost_nonneg hk
  have t : 0 ≤ ∑' n : ℤ, 1/(n:ℝ)^2 := tsum_nonneg fun n => by positivity
  unfold spectrumCost
  positivity

theorem forcing_coeff {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {K : ℝ} (hk : 1 ≤ K)
    (hu : jetEn 1 f ≤ K) (hv : jetEn 2 f ≤ K) (n : ℤ) :
    ‖coeff (fun s => (phaseNonlin f s:ℂ)) n‖ ≤ forcingCost K := by
  let N := phaseNonlin f
  have c : Continuous N := phaseNonlin_cont sm
  have d : Continuous (fun s => character n s * (N s:ℂ)) :=
    (character_cont n).mul (Complex.continuous_ofReal.comp c)
  have i : Continuous (fun s => 1 + N s ^ 2) := by fun_prop
  have step (s : ℝ) (_ : s ∈ Icc 0 period) :
      ‖character n s * (N s:ℂ)‖ ≤ 1 + N s ^ 2 := by
    rw [norm_mul,show ‖character n s‖=1 by rw [character,fourier_apply,Circle.norm_coe],
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (N s+1)], by nlinarith [sq_nonneg (N s-1)]⟩
  have q := (intervalIntegral.norm_integral_le_integral_norm
    (f:=fun s => character n s * (N s:ℂ)) period_pos.le).trans
      (intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
        (d.norm.intervalIntegrable ..) (i.intervalIntegrable ..) step)
  rw [intervalIntegral.integral_add (f:=fun _ => (1:ℝ)) (g:=fun s => N s ^ 2)
      intervalIntegrable_const ((c.pow 2).intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at q
  rw [coeff_integral,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr period_pos),forcingCost]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr period_pos).le
  apply q.trans
  have h2 := jetEn_nonneg 2 f
  have h0 := zero_le_one.trans hk
  exact add_le_add_right ((nonlinear_energy sm per hk hu).trans (by gcongr)) _

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.forcing_coeff
