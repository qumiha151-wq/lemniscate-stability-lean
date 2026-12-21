import Migration.Carrier.GraphCoefficients

/-! # Exact metric and curvature numerators and their spatial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def mx (t s : ℝ) := 2*t*(V.along t s * V.ax s + V.across t s * V.w s)
def mxx (t s : ℝ) := 2*t*(V.along t s * V.axx s + V.across t s * V.z s +
  t*(V.ax s^2 + V.w s^2))
def detX (t s : ℝ) := p s * V.metric t s + k s * V.mx t s + t * V.z s + t^2 * V.det2x s
def detXX (t s : ℝ) := -(k s)^3/2 * V.metric t s + 2*p s*V.mx t s +
  k s*V.mxx t s + t * V.r s + t^2 * V.det2xx s

theorem metric_d (t s : ℝ) : HasDerivAt (V.metric t) (V.mx t s) s := by
  apply (((V.along_d t s).pow 2).add ((V.across_d t s).pow 2)).congr_deriv
  simp only [mx,Nat.cast_ofNat]
  ring

theorem mx_d (t s : ℝ) : HasDerivAt (V.mx t) (V.mxx t s) s := by
  apply ((((V.along_d t s).mul (V.ax_d s)).add
    ((V.across_d t s).mul (V.dw s))).const_mul (2*t)).congr_deriv
  unfold mxx; ring

theorem det_d (t s : ℝ) : HasDerivAt (V.det t) (V.detX t s) s := by
  apply ((((k_d s).mul (V.metric_d t s)).add ((V.dw s).const_mul t)).add
    ((V.det2_d s).const_mul (t^2))).congr_deriv
  unfold detX; ring

theorem detX_d (t s : ℝ) : HasDerivAt (V.detX t) (V.detXX t s) s := by
  apply (((((p_d s).mul (V.metric_d t s)).add ((k_d s).mul (V.mx_d t s))).add
    ((V.dz s).const_mul t)).add ((V.det2x_d s).const_mul (t^2))).congr_deriv
  unfold detXX; ring

theorem speed_d (a : 0 < V.along t s) :
    HasDerivAt (V.speed t) (V.mx t s / (2 * V.speed t s)) s :=
  (V.metric_d t s).sqrt (V.metric_pos a).ne'

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.metric_d
#print axioms MigrationGeometry.Carrier.Jet.detX_d
