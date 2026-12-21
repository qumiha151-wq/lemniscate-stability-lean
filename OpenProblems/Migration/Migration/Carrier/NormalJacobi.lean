import Migration.Carrier.NormalRatios

/-! # Recover the Jacobi operator used in the spectral proof with all constants and signs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable (V : Jet) (x : ℝ)

theorem unit_normal (x : ℝ) (a : ℝ) : transverse x (N x*(a:ℂ)) = a := by
  rw [transverse,N,← mul_assoc,mul_left_comm (conj (T x)) Complex.I,Complex.conj_mul',T_norm]
  simp

theorem temporal (x : ℝ) (z : ℂ) (a : ℝ) :
    transverse x (weight z * (z*N x*(a:ℂ))) = ‖z‖^4*a := by
  rw [← mul_assoc,← mul_assoc,weight_mul,← Complex.ofReal_pow,mul_assoc,transverse_scale,unit_normal]

theorem spatial :
    -transverse x (((3*stress:ℝ):ℂ)*conj (one V x)) +
      ((three V x).im - k x*(two V x).re) = V.J x := by
  rw [transverse_scale,transverse_eq]
  simp only [tx,ty,one,two,three,pair,Complex.conj_re,Complex.conj_im,Complex.add_im,
    Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.mul_re,
    Complex.I_re,Complex.I_im,b₂,Jet.J]
  have u := stress_pos
  field_simp
  ring

def input (z : ℂ) (w : ℝ) : Fields :=
  (z*ratio V x,z*one V x,z*two V x,z*three V x,z*N x*(w:ℂ))

theorem jacobi {z : ℂ} (u : z ≠ 0) (w : ℝ) :
    jac x (frozen z) (input V x z w) = ‖z‖^4*w + V.J x := by
  rw [input,frozen_jac u,transverse_sub,temporal,mul_div_cancel_left₀ _ u,
    mul_div_cancel_left₀ _ u,mul_div_cancel_left₀ _ u,← spatial V x]
  ring

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.temporal
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.spatial
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.jacobi
