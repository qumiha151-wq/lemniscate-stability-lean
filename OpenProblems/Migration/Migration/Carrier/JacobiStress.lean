import Migration.Carrier.CellIndex

/-! # The linearized stress and its exact divergence for every normal field -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def dK (s : ℝ) := V.w s + (k s)^2*V.v s
def A (s : ℝ) := k s*V.dK s - p s*V.u s
def B (s : ℝ) := V.z s + 3/2*(k s)^2*V.u s + 3*k s*p s*V.v s

theorem dK_d (s : ℝ) :
    HasDerivAt V.dK (V.z s+2*k s*p s*V.v s+(k s)^2*V.u s) s := by
  apply ((V.dw s).add (((k_d s).pow 2).mul (V.dv s))).congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply]
  ring

theorem A_d (s : ℝ) : HasDerivAt V.A (k s * V.B s) s := by
  apply (((k_d s).mul (V.dK_d s)).sub ((p_d s).mul (V.du s))).congr_deriv
  unfold dK B
  ring

theorem B_d (s : ℝ) : HasDerivAt V.B (V.J s - k s * V.A s) s := by
  apply (((V.dz s).add ((((k_d s).pow 2).const_mul (3/2)).mul (V.du s))).add
    ((((k_d s).const_mul 3).mul (p_d s)).mul (V.dv s))).congr_deriv
  simp only [J,A,dK,Nat.cast_ofNat,Pi.pow_apply,Pi.mul_apply]
  ring

def dil (s : ℝ) := -(V.A s*tx s-V.B s*ty s)/(2*stress)
def rot (s : ℝ) := (V.A s*ty s+V.B s*tx s)/stress

theorem dil_d (s : ℝ) : HasDerivAt V.dil (ty s/(2*stress) * V.J s) s := by
  apply ((((V.A_d s).mul (tx_d s)).sub
    ((V.B_d s).mul (ty_d s))).neg.div_const _).congr_deriv
  ring

theorem rot_d (s : ℝ) : HasDerivAt V.rot (tx s/stress * V.J s) s := by
  apply ((((V.A_d s).mul (ty_d s)).add
    ((V.B_d s).mul (tx_d s))).div_const _).congr_deriv
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.dil_d
#print axioms MigrationGeometry.Carrier.Jet.rot_d
