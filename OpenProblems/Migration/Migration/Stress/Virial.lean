import Migration.Stress.Interval
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Migration.Stress.Loop

/-! Sharp Wirtinger inequality and the constant-stress cancellation by closure. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem periodic_wirtinger {L : ℝ} (hL : 0<L) (f g : ℝ → ℂ) (hper : f L = f 0)
    (hf : ∀ s, HasDerivAt f (g s) s) (hg : Continuous g)
    (hmean : (∫ s in 0..L, f s) = 0) :
    (2*Real.pi)^2 * (∫ s in 0..L, ‖f s‖^2) ≤ L^2 * (∫ s in 0..L, ‖g s‖^2) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have lp (v : ℝ → ℂ) (hv : Continuous v) : MemLp v 2 (volume.restrict (Ioc 0 L)) := by
    apply (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
    exact ((hv.norm.pow 2).intervalIntegrable 0 L).1
  have point (n : ℤ) : (2*Real.pi)^2 * ‖fourierCoeffOn hL f n‖^2 ≤
      L^2 * ‖fourierCoeffOn hL g n‖^2 := by
    by_cases hn : n=0
    · subst n
      have hz : fourierCoeffOn hL f 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]; simp [hmean]
      rw [hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
      positivity
    · have h := fourierCoeffOn_of_hasDerivAt hL hn (fun x _ => hf x) (hg.intervalIntegrable _ _)
      rw [hper,sub_self,mul_zero,zero_sub] at h
      have eqn := congrArg norm h
      simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,mul_one,Complex.norm_intCast,abs_of_pos hL,abs_of_pos Real.pi_pos,
        Complex.ofReal_zero,sub_zero,Complex.norm_ofNat] at eqn
      have hnat : (1:ℝ) ≤ |(n:ℝ)| := by
        exact_mod_cast Int.one_le_abs hn
      have hprod : ‖fourierCoeffOn hL f n‖ * (2*Real.pi*|(n:ℝ)|) =
          L * ‖fourierCoeffOn hL g n‖ := by
        rw [eqn]
        field_simp [Real.pi_ne_zero, (by linarith : |(n:ℝ)| ≠ 0)]
      have hp : (2*Real.pi)*‖fourierCoeffOn hL f n‖ ≤ L*‖fourierCoeffOn hL g n‖ := by
        rw [← hprod]
        nlinarith only [mul_le_mul_of_nonneg_left hnat (show 0 ≤ (2*Real.pi)*‖fourierCoeffOn hL f n‖ by positivity)]
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hp 2
  have bound := hasSum_le point
    ((hasSum_sq_fourierCoeffOn hL (lp f hc)).mul_left ((2*Real.pi)^2))
    ((hasSum_sq_fourierCoeffOn hL (lp g hg)).mul_left (L^2))
  simp only [sub_zero, smul_eq_mul] at bound
  apply (le_of_mul_le_mul_left (a:=L⁻¹) _ (inv_pos.mpr hL))
  linarith only [bound,show L⁻¹ * ((2*Real.pi)^2 * (∫ s in 0..L, ‖f s‖^2)) =
        (2*Real.pi)^2 * (L⁻¹ * (∫ s in 0..L, ‖f s‖^2)) by ring,
    show L⁻¹*(L^2*(∫ s in 0..L, ‖g s‖^2))=L^2*(L⁻¹*(∫ s in 0..L, ‖g s‖^2)) by ring]

end

section

open Real MeasureTheory
open scoped Interval

namespace Loop
variable {p : Jet} {L : ℝ} (h : Loop p L)
include h

/-- A constant vector may be subtracted at no cost, by closure.
The imaginary part also vanishes since it integrates the curvature derivative. -/
theorem work (a : ℂ) :
    (∫ s in (0:ℝ)..L, (p.V s-a)*conj (p.T s)) = (p.energy L:ℂ) := by
  have iden : (fun s => (p.V s-a)*conj (p.T s)) =
      (fun s => ((p.k s^2/2:ℝ):ℂ) + Complex.I*(p.dk s:ℂ) - a * conj (p.T s)) := by
    funext s
    rw [sub_mul,Jet.V,mul_assoc,Complex.mul_conj',p.T_unit]
    push_cast
    ring
  have cf : Continuous (fun s => ((p.k s^2/2:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((p.ck.pow 2).div_const 2)
  have cg : Continuous (fun s => Complex.I*(p.dk s:ℂ)) :=
    (Complex.continuous_ofReal.comp p.cdk).const_mul _
  have ck : Continuous (fun s => a * conj (p.T s)) :=
    (continuous_star.comp p.cT).const_mul _
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L)
    (fun s _ => p.d0 s) (p.cdk.intervalIntegrable _ _)
  rw [iden,intervalIntegral.integral_sub (f:= fun s => ((p.k s^2/2:ℝ):ℂ) + Complex.I*(p.dk s:ℂ)) ((cf.add cg).intervalIntegrable ..)
    (ck.intervalIntegrable ..),intervalIntegral.integral_add (cf.intervalIntegrable ..)
    (cg.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.intervalIntegral_conj,h.closes,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,hd,h.k0]
  simp [Jet.energy,intervalIntegral.integral_div]

/-- The sharp virial inequality follows from mean subtraction on stress.
It is saturated by circles. -/
theorem virial : (2*π)^2 * p.energy L^2 ≤ L^3*p.diss L := by
  let a := L⁻¹ • (∫ s in (0:ℝ)..L, p.V s)
  let y := fun s => p.V s - a
  let g := fun s => (p.F s:ℂ)*p.N s
  have cy : Continuous y := p.cV.sub continuous_const
  have cg : Continuous g := (Complex.continuous_ofReal.comp p.cF).mul p.cN
  have hy : (∫ s in (0:ℝ)..L, y s) = 0 := by
    unfold y a
    rw [intervalIntegral.integral_sub (p.cV.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_smul,mul_inv_cancel₀ h.pos.ne',one_smul,sub_self]
  have per : y L = y 0 := by unfold y; rw [h.V0]
  have w := periodic_wirtinger h.pos y g per (fun s => (p.V_deriv s).sub_const _) cg hy
  have gn : (fun s => ‖g s‖^2) = (fun s => p.F s^2) := by
    funext s
    simp [g,p.N_unit,sq_abs]
  rw [gn] at w
  have b := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun s => (p.V s-a)*conj (p.T s)) h.pos.le
  rw [h.work,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.E] at b
  simp only [norm_mul,RCLike.norm_conj,p.T_unit,mul_one] at b
  have q := sq_mass h.pos.le cy.norm
  simp only [abs_norm,sub_zero] at q
  have e := (pow_le_pow_left₀ h.E b 2).trans q
  have t := mul_le_mul_of_nonneg_left e (sq_nonneg (2*π))
  unfold Jet.diss
  linarith only [t,mul_le_mul_of_nonneg_left w h.pos.le]

theorem virial36 : 36 * p.energy L^2 ≤ L^3*p.diss L := by
  have b : (36:ℝ) ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans h.virial

end Loop

end

end MigrationGeometry.Stress
