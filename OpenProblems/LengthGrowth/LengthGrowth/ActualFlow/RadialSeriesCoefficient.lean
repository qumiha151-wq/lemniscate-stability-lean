import LengthGrowth.ActualFlow.RadialFourierInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory AddCircle TopologicalSpace
namespace LengthGrowth.RadialWiener.Coefficients

def wave (n : ℤ) := radialWave (n:ℝ)
def field (a : ℤ → ℂ) (x : ℝ) := ∑'n,a n*wave n x
theorem norm_wave (n : ℤ) (x : ℝ) : ‖wave n x‖=1 := axis_norm _
theorem wave_add (i j : ℤ) (x : ℝ) : wave (i+j) x=wave i x*wave j x := by
  unfold wave radialWave axis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem character_wave (n : ℤ) (s : ℝ) : character n s = wave (-n) s := by
  rw [character,fourier_coe_apply]
  unfold wave radialWave axis period
  congr 1
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]
  ring

theorem coeff_wave (k n : ℤ) : coeff (wave k) n=Pi.single (M:=fun _=>ℂ) k 1 n := by
  let _ : Fact (0<period) := ⟨period_pos⟩
  have r := congrFun (fourierCoeff_fourier (T:=period) k) n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at r
  rw [coeff_integral]
  simp_rw [character_wave]
  simpa only [zero_add,physical_wave,smul_eq_mul,wave] using r

theorem coeff_field {a : ℤ → ℂ} (sa : Summable (fun n => ‖a n‖)) (n : ℤ) :
    coeff (field a) n = a n := by
  let f : ℤ → C(ℝ,ℂ) := fun k => ⟨fun x=>wave (-n) x*(a k*wave k x),
    by dsimp [wave,radialWave,axis];fun_prop⟩
  let K : Compacts ℝ := ⟨uIcc 0 period,isCompact_uIcc⟩
  have dom (k : ℤ) : ‖(f k).restrict (K:Set ℝ)‖≤‖a k‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖wave (-n) x*(a k*wave k x)‖≤‖a k‖
    simp only [norm_mul,norm_wave,one_mul,mul_one,le_rfl]
  have hs : Summable (fun k:ℤ=>‖(f k).restrict (K:Set ℝ)‖) :=
    .of_nonneg_of_le (fun _=>norm_nonneg _) dom sa
  have hi := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a:=0) (b:=period) (f:=f) hs
  have mult (x : ℝ) : (∑' k:ℤ,f k x)=wave (-n) x*field a x := tsum_mul_left
  simp_rw [mult] at hi
  have eqn (k : ℤ) : coeff (fun x=>a k*wave k x) n=a k*Pi.single (M:=fun _=>ℂ) k 1 n :=
    (fourierCoeffOn.const_smul (wave k) (a k) n period_pos).trans (congrArg (fun z:ℂ=>a k*z) (coeff_wave k n))
  have sum : HasSum (fun k => coeff (fun x=>a k*wave k x) n) (coeff (field a) n) := by
    simpa only [coeff_integral,character_wave,f,ContinuousMap.coe_mk] using hi.const_smul (1/period:ℝ)
  have H := sum.tsum_eq.symm
  simp_rw [eqn] at H
  rw [H,tsum_eq_single n]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne (Ne.symm hk)]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.coeff_field
