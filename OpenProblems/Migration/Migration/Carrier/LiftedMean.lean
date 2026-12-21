import Migration.Carrier.HeadVariation

/-! # The translation equation in physical units, retaining all first derivative terms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z : ℂ}

theorem linear_scale (c : ℝ) (z a h j w : ℂ) :
    linearPhase z a ((c:ℂ)*h) ((c:ℂ)*j) ((c:ℂ)*w) = (c:ℂ)*linearPhase z a h j w := by
  simp only [linearPhase,rateD,phaseRate,map_mul,Complex.conj_ofReal,div_eq_mul_inv]
  ring

def translation (e : ℝ) (z a h j w : ℂ) (x : ℝ) :=
  e * linearHead z a (((e/drift:ℝ):ℂ)*h) (((e/drift:ℝ):ℂ)*j) (((e/drift:ℝ):ℂ)*w) x

theorem translation_point (e : ℝ) (z a h j w : ℂ) (x : ℝ) :
    translation e z a h j w x =
      transverse x (((clockFactor*e^2:ℝ):ℂ)*(linearPhase z a h j w / z)) := by
  rw [translation,linearHead,linear_scale,← transverse_scale,clockFactor]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  ring

theorem translation_mean (e : ℝ) (z a h j w : ℂ) :
    meanN (translation e z a h j w) =
      ((clockFactor*e^2:ℝ):ℂ)*mass (linearPhase z a h j w / z) := by
  rw [funext (translation_point e z a h j w),mean_transverse,mass_scale]

theorem translation_kernel (b : e ≠ (0:ℝ)) (u : z ≠ 0) (a h j w : ℂ) :
    meanN (translation e z a h j w) = 0 ↔ linearPhase z a h j w = 0 := by
  have p := Complex.ofReal_ne_zero.mpr (mul_pos clock_pos (sq_pos_of_ne_zero b)).ne'
  rw [translation_mean,mul_eq_zero,or_iff_right p,mass_zero,div_eq_zero_iff,or_iff_left u]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.linear_scale
#print axioms MigrationGeometry.Carrier.Modulation.translation_point
#print axioms MigrationGeometry.Carrier.Modulation.translation_mean
#print axioms MigrationGeometry.Carrier.Modulation.translation_kernel
