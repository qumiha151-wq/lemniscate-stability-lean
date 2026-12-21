import Migration.Carrier.MetricVariation

/-! # Two derivatives of the exact energy density with respect to amplitude -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def factor (t s : ℝ) := 1 / V.speed t s ^5
def factor1 (t s : ℝ) := -5 * V.speed1 t s / V.speed t s ^6
def factor2 (t s : ℝ) :=
  30 * V.speed1 t s ^2 / V.speed t s ^7 - 5 * V.speed2 t s / V.speed t s ^6
def density1 (t s : ℝ) :=
  V.det t s * V.det1 t s * V.factor t s + V.det t s ^2 / 2 * V.factor1 t s
def density2 (t s : ℝ) :=
  (V.det1 t s ^2 + V.det t s * V.detD s) * V.factor t s +
    2 * V.det t s * V.det1 t s * V.factor1 t s + V.det t s ^2 / 2 * V.factor2 t s

theorem factor_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.factor x s) (V.factor1 t s) t := by
  have h := V.speed_pos a
  apply ((hasDerivAt_const t (1:ℝ)).div ((V.speed_t a).pow 5) (pow_ne_zero _ h.ne')).congr_deriv
  simp only [Nat.cast_ofNat,factor1,Pi.pow_apply]
  field_simp
  ring

theorem factor1_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.factor1 x s) (V.factor2 t s) t := by
  have h := V.speed_pos a
  apply (((V.speed1_t a).const_mul (-5)).div ((V.speed_t a).pow 6)
    (pow_ne_zero _ h.ne')).congr_deriv
  simp only [Nat.cast_ofNat,factor2,Pi.pow_apply]
  field_simp
  ring

theorem density_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.density x s) (V.density1 t s) t := by
  apply ((((V.det_t t s).pow 2).div_const 2).mul (V.factor_t a)).congr_deriv
  simp only [density1,Nat.cast_ofNat,Pi.pow_apply]
  ring

theorem density1_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.density1 x s) (V.density2 t s) t := by
  apply ((((V.det_t t s).mul (V.det1_t t s)).mul (V.factor_t a)).add
    ((((V.det_t t s).pow 2).div_const 2).mul (V.factor1_t a))).congr_deriv
  simp only [density2,Nat.cast_ofNat,Pi.pow_apply,Pi.mul_apply]
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.density_t
#print axioms MigrationGeometry.Carrier.Jet.density1_t
