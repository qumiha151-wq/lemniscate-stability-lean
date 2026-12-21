import Migration.Carrier.SlowData

/-! # Factor differences of the complex metric and the logarithmic velocity without singular step quotients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable (D : Scale) (e : ℝ)

def weightStep :=
  D.f * (conj (D.value e))^2 + D.z * conj D.f * (conj (D.value e)+conj D.z)

theorem weight_diff : weight (D.value e) = weight D.z + (e:ℂ)^2*D.weightStep e := by
  have d : conj (D.value e) - conj D.z = (e:ℂ)^2 * conj D.f := by
    rw [value,map_add,map_mul,map_pow,Complex.conj_ofReal,add_sub_cancel_left]
  have h : D.value e - D.z = (e:ℂ)^2 * D.f := add_sub_cancel_left _ _
  unfold weight weightStep
  linear_combination (conj (D.value e))^2 * h + D.z*(conj (D.value e)+conj D.z) * d

def slopeStep := (D.g - (e:ℂ) * D.f * (D.a / D.z)) / D.value e

theorem slope_diff (u : D.z ≠ 0) (v : D.value e ≠ 0) :
    D.q e = D.a / D.z + (e:ℂ) * D.slopeStep e := by
  unfold q slopeStep
  field_simp
  unfold value slope
  ring

def balance := weight D.z * D.V - ((3*stress:ℝ):ℂ) * conj (D.a / D.z)

theorem balance_eq (u : D.z ≠ 0) :
    D.balance = 0 ↔ D.V = ((3*stress:ℝ):ℂ) * phaseRate D.z D.a := by
  rw [balance,sub_eq_zero,← rate_eq u,mul_left_comm ((3*stress:ℝ):ℂ),
    mul_right_inj' (weight_ne u)]

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.weight_diff
#print axioms MigrationGeometry.Carrier.Modulation.Scale.slope_diff
#print axioms MigrationGeometry.Carrier.Modulation.Scale.balance_eq
