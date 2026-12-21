import Migration.Carrier.SlowDifferences

/-! # The weighted imbalance and all remaining nonlinear terms have explicit second-order coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable (D : Scale) (e : ℝ)

def imbalance :=
  weight (D.value e) * D.W + (e:ℂ) * D.weightStep e * D.V -
    ((3*stress:ℝ):ℂ)*conj (D.slopeStep e)

theorem velocity_diff (u : D.z ≠ 0) (v : D.value e ≠ 0) :
    weight (D.value e) * D.velocity e - ((3*stress:ℝ):ℂ)*conj ((e:ℂ) * D.q e) =
      (e:ℂ)*D.balance + (e:ℂ)^2 * D.imbalance e := by
  rw [velocity,imbalance,balance,D.slope_diff e u v,D.weight_diff e,map_mul,map_add,map_mul,
    Complex.conj_ofReal]
  ring

def tailTerm (x : ℝ) :=
  (D.q₂ e).im - 3*e*(D.q e).re*(D.q₁ e).im -
    (D.q₁ e).re * (k x+e*(D.q e).im) +
    2*(D.q e).re^2*(k x+e*(D.q e).im) +
    3/2*k x*(D.q e).im^2 + e*(D.q e).im^3/2

theorem rest_eq (x : ℝ) :
    rest x ((e:ℂ)*D.q e) ((e:ℂ)^2*D.q₁ e) ((e:ℂ)^2*D.q₂ e) =
      e^2 * D.tailTerm e x := by
  rw [← Complex.ofReal_pow]
  simp only [rest,tailTerm,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

def remainder (x : ℝ) := transverse x (D.imbalance e) + D.tailTerm e x

theorem exact_split (x : ℝ) (u : D.z ≠ 0) (v : D.value e ≠ 0) :
    transverse x (weight (D.value e) * D.velocity e - ((3*stress:ℝ):ℂ)*conj ((e:ℂ)*D.q e))
      + rest x ((e:ℂ)*D.q e) ((e:ℂ)^2*D.q₁ e) ((e:ℂ)^2*D.q₂ e) =
      e * transverse x D.balance + e^2 * D.remainder e x := by
  rw [D.velocity_diff e u v,rest_eq,← Complex.ofReal_pow,
    show ∀ z w, transverse x (z+w) = transverse x z + transverse x w by
      intro z w; rw [transverse,transverse,transverse,mul_add,Complex.add_im],
    transverse_scale,transverse_scale,remainder]
  ring

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.velocity_diff
#print axioms MigrationGeometry.Carrier.Modulation.Scale.exact_split
