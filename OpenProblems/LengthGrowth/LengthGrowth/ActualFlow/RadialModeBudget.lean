import LengthGrowth.ActualFlow.RadialWienerSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set MeasureTheory
open scoped Interval RealInnerProductSpace
namespace LengthGrowth.RadialWiener

private def smoothNorm (z : ℂ) (δ : ℝ) := Real.sqrt (‖z‖^2 + δ^2)

private theorem smoothNorm_bounds (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    0 < smoothNorm z δ ∧ ‖z‖ ≤ smoothNorm z δ ∧ smoothNorm z δ ≤ ‖z‖ + δ := by
  have sq := Real.sq_sqrt (show 0 ≤ ‖z‖^2 + δ^2 by positivity)
  have pos : 0 < Real.sqrt (‖z‖^2 + δ^2) := Real.sqrt_pos.mpr (by positivity)
  unfold smoothNorm
  exact ⟨pos, by nlinarith [norm_nonneg z, sq_nonneg δ],
    by nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) hd.le]⟩

private theorem smoothNorm_dissipation (z g : ℂ) {δ μ : ℝ} (hd : 0 < δ) (hm : 0 ≤ μ) :
    inner ℝ z (g - μ • z) / smoothNorm z δ ≤ ‖g‖ - μ * ‖z‖ + μ * δ := by
  obtain ⟨pos, lower, upper⟩ := smoothNorm_bounds z hd
  rw [div_le_iff₀ pos, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := real_inner_le_norm z g
  have err : μ * ‖z‖ * (smoothNorm z δ - ‖z‖) ≤ μ * δ * smoothNorm z δ := by
    calc
      _ ≤ μ * ‖z‖ * δ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hm (norm_nonneg z))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left lower (mul_nonneg hm hd.le)]
  nlinarith [mul_le_mul_of_nonneg_right lower (norm_nonneg g)]

/-- Each complex Fourier coefficient contributes its full integrated linear
damping to the balance, even on intervals containing zeros of the coefficient. -/
theorem complex_mode_budget {a b μ : ℝ} (hab : a ≤ b) (hm : 0 ≤ μ)
    {C G : ℝ → ℂ} (hC : ContinuousOn C (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (ode : ∀ t ∈ Ioo a b, HasDerivAt C (G t - μ • C t) t) :
    ‖C b‖ + μ * (∫ t in a..b, ‖C t‖) ≤ ‖C a‖ + ∫ t in a..b, ‖G t‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let K := 1 + μ * (b-a)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := ε / K
  have hd : 0 < δ := div_pos hε hK
  have scale : δ * K = ε := div_mul_cancel₀ ε hK.ne'
  let S := fun t => smoothNorm (C t) δ
  let D := fun t => inner ℝ (C t) (G t - μ • C t) / S t
  let φ := fun t => ‖G t‖ - μ * ‖C t‖ + μ * δ
  have hS : ContinuousOn S (Icc a b) := (hC.norm.pow 2 |>.add continuousOn_const).sqrt
  have hD (t) (ht : t ∈ Ioo a b) : HasDerivAt S (D t) t := by
    have drv := (((ode t ht).norm_sq.add_const (δ^2)).sqrt
      (show ‖C t‖ ^ 2 + δ^2 ≠ 0 by positivity))
    apply drv.congr_deriv
    dsimp [S,D,smoothNorm]
    ring
  have hφ : ContinuousOn φ (Icc a b) :=
    (hG.norm.sub (continuousOn_const.mul hC.norm)).add continuousOn_const
  have cmp := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hS
      (fun t ht => (hD t ht).hasDerivWithinAt) (hφ.integrableOn_compact isCompact_Icc)
      (fun t _ => smoothNorm_dissipation (C t) (G t) hd hm)
  have ci : IntervalIntegrable (fun t => ‖C t‖) volume a b := hC.norm.intervalIntegrable_of_Icc hab
  have gi : IntervalIntegrable (fun t => ‖G t‖) volume a b := hG.norm.intervalIntegrable_of_Icc hab
  have mi := ci.const_mul μ
  change S b - S a ≤ ∫ t in a..b, (‖G t‖ - μ * ‖C t‖ + μ * δ) at cmp
  rw [intervalIntegral.integral_add (gi.sub mi) intervalIntegrable_const,
    intervalIntegral.integral_sub gi mi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at cmp
  obtain ⟨_, lb, _⟩ := smoothNorm_bounds (C b) hd
  obtain ⟨_, _, ua⟩ := smoothNorm_bounds (C a) hd
  dsimp [S] at cmp
  dsimp [K] at scale
  nlinarith

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.complex_mode_budget
