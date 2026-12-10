import LengthGrowth.ActualFlow.RadialPolarGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
open Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

def updatedPhase (z z₀ : ℂ) (y₀ : ℝ) := y₀+Complex.arg (z/z₀)

private theorem axis_add (x y : ℝ) : axis (x+y)=axis x*axis y := by
  unfold axis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem position_from_updated_phase {z z₀ : ℂ} {y₀ : ℝ} (nz : z₀≠0)
    (base : z₀=(‖z₀‖:ℂ)*axis y₀) : z=(‖z‖:ℂ)*axis (updatedPhase z z₀ y₀) := by
  let q := z/z₀
  have zq : q*z₀=z := div_mul_cancel₀ z nz
  have size : ‖z‖=‖q‖*‖z₀‖ := by rw [←zq,norm_mul]
  have polar : (‖q‖:ℂ)*axis (Complex.arg q)=q := Complex.norm_mul_exp_arg_mul_I q
  rw [size,updatedPhase,axis_add,Complex.ofReal_mul]
  change z= ((‖q‖:ℂ)*(‖z₀‖:ℂ))*(axis y₀*axis (Complex.arg q))
  calc
    _ = q*z₀ := zq.symm
    _ = ((‖q‖:ℂ)*axis (Complex.arg q))*((‖z₀‖:ℂ)*axis y₀) := congrArg₂ (·*·) polar.symm base
    _ = _ := by ring

theorem updated_phase_drift {P A : ℝ} {z z₀ : ℝ → ℂ} {θ : ℝ → ℝ}
    (zp : Function.Periodic z P) (basep : Function.Periodic z₀ P) (shift : ∀u, θ (u+P)=θ u + A) (u : ℝ) :
    updatedPhase (z (u+P)) (z₀ (u+P)) (θ (u+P))=updatedPhase (z u) (z₀ u) (θ u)+A := by
  rw [zp,basep,shift]
  unfold updatedPhase
  ring

theorem right_half_of_close {z z₀ : ℂ} (close : ‖z-z₀‖ < ‖z₀‖) :
    0 < (z/z₀).re := by
  have nz : z₀ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt close)
  have dist : ‖z/z₀-1‖ < 1 := by
    rw [show z/z₀-1=(z-z₀)/z₀ by field_simp,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr nz)).mpr close
  have re := Complex.abs_re_le_norm (z/z₀-1)
  rw [Complex.sub_re,Complex.one_re] at re
  linarith [neg_le_abs ((z/z₀).re-1)]

theorem smooth_phase_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z z₀ : E → ℂ} {θ : E → ℝ} {x : E}
    (s : ContDiffAt ℝ ∞ z x) (s₀ : ContDiffAt ℝ ∞ z₀ x) (sθ : ContDiffAt ℝ ∞ θ x)
    (close : ‖z x-z₀ x‖ < ‖z₀ x‖) :
    ContDiffAt ℝ ∞ (fun u => updatedPhase (z u) (z₀ u) (θ u)) x := by
  have nz : z₀ x≠0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt close)
  have slit : z x/z₀ x ∈ Complex.slitPlane := Or.inl (right_half_of_close close)
  have log : ContDiffAt ℝ ∞ Complex.log (z x/z₀ x) := (Complex.contDiffAt_log (n:=∞) slit).restrict_scalars ℝ
  have divs : ContDiffAt ℝ ∞ (fun u=>z u/z₀ u) x := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using s.mul (s₀.inv nz)
  have logs := ContDiffAt.comp (f:=fun u=>z u/z₀ u) (g:=Complex.log) x log divs
  have imag := Complex.imCLM.contDiff.contDiffAt.comp x logs
  have phase : ContDiffAt ℝ ∞ (fun u => Complex.arg (z u/z₀ u)) x := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using imag
  exact sθ.add phase

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.smooth_phase_update
