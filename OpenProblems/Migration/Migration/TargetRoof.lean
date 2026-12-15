import Migration.TargetFactor
import Migration.TargetTangent

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A one-sided spectral factor controls the whole circumference. -/
def roof (x : ℝ) := 0 - (factor x * reverseFactor x).re

theorem roof_deriv (x : ℝ) :
    HasDerivAt roof (-(deriv factor x * reverseFactor x + factor x*deriv reverseFactor x).re) x := by
  have d := (factor_diff x).hasDerivAt.mul (reverse_diff x).hasDerivAt
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d).const_sub (0)

theorem roof_cap (x : ℝ) : roof x ≤ 0 := by
  rw [roof,reverse_factor]
  apply sub_le_self
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg (factor x).re,sq_nonneg (factor x).im]

theorem roof_slope (x : ℝ) : |deriv roof x + (model x).re| ≤ 1/20000 := by
  have e : ‖capRes.signal (-144) x / (2:ℂ)^104‖ ≤ 1/20000 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (capRes.signal_norm_le (-144) x) (by positivity)).trans
      (by exact_mod_cast cap_bound)
  rw [←cap_residual] at e
  have r := (Complex.abs_re_le_norm _).trans e
  rw [reverse_model] at r
  simp only [Complex.neg_re,Complex.add_re,Complex.div_ofNat_re,Complex.star_def,Complex.conj_re] at r
  rw [(roof_deriv x).deriv,Complex.add_re]
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  exact abs_le.mpr ⟨by linarith only [r₂],by linarith only [r₁]⟩

theorem roof_periodic : Function.Periodic roof period := by
  have h : Function.Periodic factor period := by
    intro x
    unfold factor trialPrimitive Table.signal
    rw [Table.wave_periodic _ _ _ x]
  intro x
  rw [roof,roof,reverse_factor,reverse_factor,h x]

private theorem sum_factor : moment false (-20) fac = (2156707667750711,-1329779877071197) :=
  by decide +kernel

theorem origin : -(317/1000) ≤ roof 0 := by
  have eq : factor 0 = zpair (2156707667750711,-1329779877071197)/(2:ℂ)^52 := by
    change fac.signal (-20) 0/(2:ℂ)^52=_
    rw [at_origin,sum_factor]
  rw [roof,reverse_factor,eq]
  norm_num [zpair,Complex.mul_re,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem projection {x : ℝ} (hx : x ∈ Icc 0 period) :
    |deriv roof x + Real.cos (wave x)| ≤ 1/16000 := by
  have b := (Complex.abs_re_le_norm _).trans (verified.close hx)
  rw [Complex.sub_re,direction,Complex.exp_mul_I] at b
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,mul_one,sub_zero,add_zero] at b
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  obtain ⟨r₁,r₂⟩ := abs_le.mp (roof_slope x)
  apply abs_le.mpr
  constructor <;> linarith only [b₁,b₂,r₁,r₂]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.roof_deriv
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.roof_cap
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.roof_slope
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.roof_periodic
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.origin
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.projection
