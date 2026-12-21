import Migration.Carrier.GraphNumerators

/-! # An exact formula for the Euler force in a regular normal graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def K (t s : ℝ) := V.det t s / V.speed t s^3
def R (t s : ℝ) := V.detX t s * V.metric t s - 3/2 * V.det t s * V.mx t s
def Rx (t s : ℝ) :=
  V.detXX t s * V.metric t s - 1/2 * V.detX t s * V.mx t s -
    3/2 * V.det t s * V.mxx t s
def P (t s : ℝ) := V.R t s / V.speed t s^6
def numerator (t s : ℝ) :=
  V.Rx t s * V.metric t s - 3 * V.R t s * V.mx t s + V.det t s^3/2
def force (t s : ℝ) := V.numerator t s / V.speed t s^9

theorem turn (a : 0 < V.along t s) :
    HasDerivAt (V.angle t) (V.speed t s * V.K t s) s := by
  have h := V.speed_pos a
  apply (V.angle_d a).congr_deriv
  rw [K,← V.speed_sq]
  field_simp

theorem K_d (a : 0 < V.along t s) :
    HasDerivAt (V.K t) (V.speed t s * V.P t s) s := by
  have h := V.speed_pos a
  apply ((V.det_d t s).div ((V.speed_d a).pow 3) (pow_ne_zero _ h.ne')).congr_deriv
  simp only [P,R,Nat.cast_ofNat,Pi.pow_apply,← V.speed_sq]
  field_simp
  ring

theorem R_d (t s : ℝ) : HasDerivAt (V.R t) (V.Rx t s) s := by
  apply (((V.detX_d t s).mul (V.metric_d t s)).sub
    (((V.det_d t s).const_mul (3/2)).mul (V.mx_d t s))).congr_deriv
  unfold Rx; ring

theorem P_d (a : 0 < V.along t s) :
    HasDerivAt (V.P t) (V.speed t s * (V.force t s - V.K t s ^3/2)) s := by
  have h := V.speed_pos a
  apply ((V.R_d t s).div ((V.speed_d a).pow 6) (pow_ne_zero _ h.ne')).congr_deriv
  simp only [force,numerator,K,Nat.cast_ofNat,Pi.pow_apply,← V.speed_sq]
  field_simp
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.K_d
#print axioms MigrationGeometry.Carrier.Jet.P_d
