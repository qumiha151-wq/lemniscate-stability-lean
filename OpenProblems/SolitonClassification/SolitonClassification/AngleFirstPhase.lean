import SolitonClassification.AngleFirstGap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace ClosedSimilarity.FullPeriod

/-- Both signs of the frequency have the same squared modulus for
a real angle. -/
theorem firstMass_real {L : ℝ} (lp : 0 < L) (θ : ℝ → ℝ) :
    firstMass lp (fun s => (θ s:ℂ)) =
      2*‖fourierCoeffOn lp (fun s => (θ s:ℂ)) 1‖^2 := by
  let f := fun s => (θ s:ℂ)
  have pair : fourierCoeffOn lp f 1 = conj (fourierCoeffOn lp f (-1)) := by
    rw [fourierCoeffOn_eq_integral,fourierCoeffOn_eq_integral,neg_neg]
    simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,
      ←intervalIntegral.intervalIntegral_conj,smul_eq_mul,f,fourier_neg]
  change ‖fourierCoeffOn lp f 1‖^2 + ‖fourierCoeffOn lp f (-1)‖^2 =
    2*‖fourierCoeffOn lp f 1‖^2
  rw [pair]
  simp
  ring

private def wave (L s : ℝ) : ℂ :=
  Complex.exp (-(2*(π:ℂ)*Complex.I*(s:ℂ)/(L:ℂ)))

private theorem wave_add (L s t : ℝ) : wave L (s+t) = wave L s * wave L t := by
  unfold wave
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

private theorem wave_period {L : ℝ} (lp : 0 < L) : Function.Periodic (wave L) L := by
  have v : wave L L = 1 := by
    unfold wave
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr lp.ne'),Complex.exp_neg,
      Complex.exp_two_pi_mul_I,inv_one]
  intro s
  rw [wave_add,v,mul_one]

private theorem coeff {L : ℝ} (lp : 0 < L) (f : ℝ → ℂ) :
    fourierCoeffOn lp f 1 = ((1/L:ℝ):ℂ)*(∫ s in (0:ℝ)..L,wave L s * f s) := by
  rw [fourierCoeffOn_eq_integral,Complex.real_smul,sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [smul_eq_mul,fourier_coe_apply]
  unfold wave
  push_cast
  congr 2
  ring

/-- Translation of the arclength origin realizes a positive real first
coefficient whenever the first harmonic is present. -/
theorem positive_phase {L : ℝ} (lp : 0 < L) (θ : ℝ → ℝ)
    (per : Function.Periodic θ L) (pos : 0 < firstMass lp (fun s => (θ s:ℂ))) :
    ∃ t a : ℝ, 0 < a ∧ firstMass lp (fun s => (θ s:ℂ)) = 2*a^2 ∧
      fourierCoeffOn lp (fun s => (θ (s+t):ℂ)) 1 = (a:ℂ) := by
  let f := fun s => (θ s:ℂ)
  let F := fourierCoeffOn lp f 1
  have eq : firstMass lp f = 2*‖F‖^2 := firstMass_real lp θ
  have fp : 0 < ‖F‖ := by
    change 0 < firstMass lp f at pos
    rw [eq] at pos
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h;rw [←h] at pos;norm_num at pos)
  let t := -(Complex.arg F)*L/(2*π)
  have scalar : wave L t = Complex.exp ((Complex.arg F:ℂ)*Complex.I) := by
    dsimp only [wave,t]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr lp.ne',Complex.ofReal_ne_zero.mpr pi_ne_zero]
  have perW : Function.Periodic (fun s => wave L s * f s) L := by
    intro s
    dsimp only [f]
    rw [wave_period lp s,per s]
  have same : (∫ s in (0:ℝ)..L,wave L (s+t)*f (s+t)) = ∫ s in (0:ℝ)..L,wave L s*f s := by
    rw [intervalIntegral.integral_comp_add_right (f:=fun s => wave L s*f s),
      zero_add,add_comm L t,perW.intervalIntegral_add_eq t 0,zero_add]
  have trans : fourierCoeffOn lp (fun s => f (s+t)) 1 * wave L t = F := by
    dsimp only [F]
    rw [coeff,coeff,mul_assoc,←intervalIntegral.integral_mul_const,←same]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [wave_add];ring
  refine ⟨t,‖F‖,fp,eq,?_⟩
  apply mul_right_cancel₀ (show wave L t ≠ 0 from Complex.exp_ne_zero _)
  rw [scalar] at trans ⊢
  rw [Complex.norm_mul_exp_arg_mul_I]
  exact trans

end ClosedSimilarity.FullPeriod
#print axioms ClosedSimilarity.FullPeriod.positive_phase
