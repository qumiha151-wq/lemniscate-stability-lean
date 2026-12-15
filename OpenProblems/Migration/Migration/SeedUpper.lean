import Migration.SeedFactor
import Migration.SeedTangent

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A one-sided spectral factor controls the whole circumference. -/
def roof (x : ℝ) := 3/125 - (factor x * reverseFactor x).re

theorem roof_deriv (x : ℝ) :
    HasDerivAt roof (-(deriv factor x * reverseFactor x + factor x*deriv reverseFactor x).re) x := by
  have d := (factor_diff x).hasDerivAt.mul (reverse_diff x).hasDerivAt
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d).const_sub (3/125)

theorem roof_cap (x : ℝ) : roof x ≤ 3/125 := by
  rw [roof,reverse_factor]
  apply sub_le_self
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg (factor x).re,sq_nonneg (factor x).im]

theorem roof_slope (x : ℝ) : |deriv roof x - (model x).re| ≤ 1/10^4 := by
  have e := residual_small capRes (-704) 4 104 cap_bound x
  rw [←cap_residual] at e
  have r := (Complex.abs_re_le_norm _).trans e
  rw [reverse_model] at r
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.star_def,Complex.conj_re] at r
  rw [(roof_deriv x).deriv,Complex.add_re]
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  exact abs_le.mpr ⟨by linarith only [r₂],by linarith only [r₁]⟩

theorem certified_upper : Upper model roof :=
  ⟨fun x => (roof_deriv x).differentiableAt,fun x _ => roof_slope x,roof_cap⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.roof_deriv
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.roof_cap
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.roof_slope
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.certified_upper
