import Migration.Carrier.FreeStraightening

/-! # Spatial derivatives of the normal graph coefficients through order four -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def axx (s : ℝ) := k s^3/2 * V.v s - 2*p s*V.u s - k s * V.w s
def axxx (s : ℝ) := 3/2*k s^2*p s*V.v s + 3/2*k s^3*V.u s -
    3*p s*V.w s - k s*V.z s

theorem aa_d (s : ℝ) : HasDerivAt V.aa (V.ax s) s := ((k_d s).mul (V.dv s)).neg

theorem ax_d (s : ℝ) : HasDerivAt V.ax (V.axx s) s := by
  apply (((p_d s).mul (V.dv s)).add ((k_d s).mul (V.du s))).neg.congr_deriv
  unfold axx; ring

theorem axx_d (s : ℝ) : HasDerivAt V.axx (V.axxx s) s := by
  apply (((((k_d s).pow 3).div_const 2).mul (V.dv s)).sub
    (((p_d s).const_mul 2).mul (V.du s)) |>.sub ((k_d s).mul (V.dw s))).congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply,axxx]
  ring

def det2x (s : ℝ) := V.aa s * V.z s - V.u s * V.axx s
def det2xx (s : ℝ) :=
  V.ax s * V.z s + V.aa s * V.r s - V.w s * V.axx s - V.u s * V.axxx s

theorem det2_d (s : ℝ) : HasDerivAt V.det2 (V.det2x s) s := by
  apply (((V.aa_d s).mul (V.dw s)).sub ((V.du s).mul (V.ax_d s))).congr_deriv
  unfold det2x; ring

theorem det2x_d (s : ℝ) : HasDerivAt V.det2x (V.det2xx s) s := by
  apply (((V.aa_d s).mul (V.dz s)).sub ((V.du s).mul (V.axx_d s))).congr_deriv
  unfold det2xx; ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.axx_d
#print axioms MigrationGeometry.Carrier.Jet.det2x_d
