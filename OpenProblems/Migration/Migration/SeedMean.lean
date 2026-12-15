import Migration.SeedLinear

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {q : ℝ → ℝ} {P : ℝ → ℂ}

theorem cseed (cq : Continuous q) : Continuous (Function.uncurry (seedDir q)) := by
  unfold seedDir direction perturb Function.uncurry
  fun_prop

theorem mean_continuous (cq : Continuous q) :
    Continuous fun a => (average (seedDir q a)).re := by
  have c : Continuous fun a => ∫ x in (0:ℝ)..period, seedDir q a x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (cseed cq) 0 period
  exact Complex.continuous_re.comp ((continuous_const (y:=period⁻¹)).smul c)

theorem cshift (cp : Continuous P) : Continuous (shift P) := by
  unfold shift
  fun_prop

theorem Fits.mean_error (h : Fits q P) {a : ℝ} (ha : |a| ≤ 1/10^5) :
    |(average (seedDir q a)).re - ((average P).re + a*(average (shift P)).re)| ≤ 1/10^6 := by
  let R := fun x => P x + (a:ℂ)*shift P x
  have cp := h.smooth.continuous
  have cr : Continuous R := cp.add (continuous_const.mul (cshift cp))
  have cd : Continuous (seedDir q a) := (cseed h.diff.continuous).comp
    (continuous_const.prodMk continuous_id)
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun x=>seedDir q a x-R x) (C:=1/10^6) (fun x hx=>by
      rw [uIoc_of_le period_pos.le] at hx
      exact h.linear ha (Ioc_subset_Icc_self hx))
  rw [sub_zero,abs_of_pos period_pos] at est
  have near : ‖average (seedDir q a)-average R‖ ≤ 1/10^6 := by
    rw [average,average,←smul_sub,←intervalIntegral.integral_sub
      (f:=seedDir q a) (g:=R) (cd.intervalIntegrable ..) (cr.intervalIntegrable ..),
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos),mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ period_pos).mpr est
  have r : average R = average P + (a:ℂ)*average (shift P) := by
    unfold R average
    rw [intervalIntegral.integral_add (f:=P) (g:=fun x => (a:ℂ)*shift P x) (cp.intervalIntegrable ..)
      ((continuous_const.mul (cshift cp)).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,smul_add,mul_smul_comm]
  have b := (Complex.abs_re_le_norm _).trans near
  simpa only [r,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using b

theorem Fits.choose (h : Fits q P)
    (tiny : |(average P).re| ≤ 1/10^6) (sign : (average (shift P)).re ≤ -2/5) :
    ∃ a, |a| ≤ 1/10^5 ∧ (average (seedDir q a)).re = 0 := by
  have lo := h.mean_error (a:=-(1/10^5)) (by norm_num)
  have hi := h.mean_error (a:=1/10^5) (by norm_num)
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' (show -(1/10^5:ℝ) ≤ 1/10^5 by norm_num)
    (mean_continuous h.diff.continuous).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨by linarith only [(abs_le.mp hi).2, (abs_le.mp tiny).2,sign],
      by linarith only [(abs_le.mp lo).1,(abs_le.mp tiny).1,sign]⟩)
  exact ⟨a,abs_le.mpr ha,e⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.cseed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.mean_continuous
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.mean_error
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.choose
