import Migration.RestartFieldProduct
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory AddCircle TopologicalSpace
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}
abbrev period : ℝ := 2*Real.pi
theorem period_pos : 0<period := by dsimp [period];positivity

/-- With the physical period 2π, the Mathlib circle character is e^(inx). -/
theorem fourier_wave (n : ℤ) (s : ℝ) : fourier n (s:AddCircle period)=wave n s := by
  rw [fourier_coe_apply]
  unfold wave period
  congr 1
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

private theorem integral_character (n : ℤ) (s : ℝ) :
    fourier n (s:AddCircle (period-0))=wave n s := by
  rw [fourier_coe_apply]
  unfold wave period
  congr 1
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]
  ring

theorem coeff_integral (g:ℝ→ℂ) (n:ℤ) :
    fourierCoeffOn period_pos g n=(1/period:ℝ) • ∫s in (0:ℝ)..period,wave (-n) s*g s := by
  rw [fourierCoeffOn_eq_integral]
  simp_rw [integral_character,smul_eq_mul]
  rw [sub_zero]

theorem coeff_wave (k n:ℤ) : fourierCoeffOn period_pos (wave k) n=Pi.single (M:=fun _=>ℂ) k 1 n := by
  let _ : Fact (0<period) := ⟨period_pos⟩
  have r:=congrFun (fourierCoeff_fourier (T:=period) k) n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at r
  rw [coeff_integral]
  simpa only [zero_add,fourier_wave,smul_eq_mul] using r

private theorem coefficient_series (a : Spectrum h) (t : Icc (0:ℝ) h) (n : ℤ) :
    HasSum (fun k=>fourierCoeffOn period_pos (fun s=>term a t s k) n)
      (fourierCoeffOn period_pos (field a t) n) := by
  let f : ℤ→C(ℝ,ℂ) := fun k=>⟨fun s=>wave (-n) s*term a t s k,
    by dsimp [term,wave];fun_prop⟩
  let K : Compacts ℝ := ⟨uIcc 0 period,isCompact_uIcc⟩
  have dom (k:ℤ) : ‖(f k).restrict (K:Set ℝ)‖≤‖a k‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro s
    change ‖wave (-n) s*term a t s k‖≤‖a k‖
    rw [norm_mul,norm_wave,one_mul]
    exact term_le .. 
  have hs : Summable (fun k:ℤ=>‖(f k).restrict (K:Set ℝ)‖) :=
    .of_nonneg_of_le (fun _=>norm_nonneg _) dom (abs_summable a)
  have hi:=intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a:=0) (b:=period) (f:=f) hs
  have mult: ∀s:ℝ,(∑' k:ℤ,f k s)=wave (-n) s*field a t s := fun s=>tsum_mul_left
  simp_rw [mult] at hi
  have weighted := hi.const_smul (1/period:ℝ)
  simpa only [coeff_integral,f,ContinuousMap.coe_mk] using weighted

/-- Integrating the rebuilt physical field recovers the supplied coefficient
for every frequency and every time of the closed restart interval. -/
theorem coeff_field (a : Spectrum h) (t : Icc (0:ℝ) h) (n : ℤ) :
    fourierCoeffOn period_pos (field a t) n=a n t := by
  have eqn (k:ℤ) : fourierCoeffOn period_pos (fun s=>term a t s k) n =
      (a k t)*Pi.single (M:=fun _=>ℂ) k 1 n := by
    exact (fourierCoeffOn.const_smul (wave k) (a k t) n period_pos).trans
      (congrArg (fun z:ℂ=>a k t*z) (coeff_wave k n))
  have H:=(coefficient_series a t n).tsum_eq.symm
  simp_rw [eqn] at H
  rw [H,tsum_eq_single n]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne (Ne.symm hk)]

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.coeff_field
