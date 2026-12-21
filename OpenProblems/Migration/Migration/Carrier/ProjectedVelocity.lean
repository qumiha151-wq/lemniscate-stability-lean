import Migration.Carrier.ForceRemainder

/-! # The same normal projection for the material velocity and the first force term -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem normal_pair (U V : ℂ) :
    inner ℝ (Complex.I * U) V = (conj U * V).im := by
  rw [real_pair,map_mul,Complex.conj_I]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.I_re,Complex.neg_im,
    Complex.I_im]
  ring

def weight (z : ℂ) := z * conj z ^ 2

theorem weight_eq (z : ℂ) : weight z = (‖z‖:ℂ)^2 * conj z := by
  rw [weight,sq,← mul_assoc,Complex.mul_conj']

theorem projected (h : deriv γ = Z*T) (v : Z x ≠ 0) (V : ℂ) :
    ‖Z x‖^3 * inner ℝ (Flow.normal γ x) V = transverse x (weight (Z x) * V) := by
  rw [Flow.normal,normal_pair,tangent_ratio]
  dsimp only
  rw [speed_product h,h,Pi.mul_apply,map_div₀,
    map_mul,Complex.conj_ofReal,transverse,weight_eq,← smul_eq_mul,← Complex.smul_im,
    Complex.real_smul,Complex.ofReal_pow]
  congr 1
  have s := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v)
  field_simp

theorem transverse_sub (x : ℝ) (z w : ℂ) :
    transverse x (z-w) = transverse x z - transverse x w := by
  rw [transverse,transverse,transverse,mul_sub,Complex.sub_im]

theorem transverse_scale (x r : ℝ) (z : ℂ) :
    transverse x ((r:ℂ)*z) = r * transverse x z := by
  rw [transverse,transverse,mul_left_comm,← Complex.real_smul,Complex.smul_im,smul_eq_mul]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.projected
#print axioms MigrationGeometry.Carrier.Modulation.weight_eq
