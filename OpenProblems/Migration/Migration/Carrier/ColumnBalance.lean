import Migration.Carrier.ColumnLaw

/-! # The tangent multiplier sees only the drift part of the phase linearization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable {D : Scale} {x e : ℝ}

def principalZ (z a h : ℂ) (x : ℝ) :=
  transverse x (weight z * (((3*stress:ℝ):ℂ)*linearPhase z a h 0 0))

theorem balance_d (u : D.z ≠ 0) (p : D.V = ((3*stress:ℝ):ℂ)*phaseRate D.z D.a)
    (h : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => transverse x (D.shift ((s:ℂ)*h)).balance)
      (principalZ D.z D.a h x) 0 := by
  let z := path D.z h
  have l : HasDerivAt z h 0 := path_d _ _ _
  have m : z 0 = D.z := path_zero _ _
  have b := phase_residual_d l (hasDerivAt_const (0:ℝ) D.a)
    (hasDerivAt_const (0:ℝ) (phaseRate D.z D.a)) (m ▸ u)
  have a := transverse_d ((weight_d l).mul (b.const_mul ((3*stress:ℝ):ℂ))) x
  simp only [m,sub_self,mul_zero,zero_add] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [l.continuousAt.eventually_ne (show z 0 ≠ 0 by rwa [m])] with s hs
  change transverse x (weight (z s)*D.V - ((3*stress:ℝ):ℂ)*conj (D.a/z s)) =
    transverse x (weight (z s)*(((3*stress:ℝ):ℂ)*(phaseRate D.z D.a - phaseRate (z s) D.a)))
  rw [p,mul_sub,mul_sub,mul_left_comm (weight (z s)) ((3*stress:ℝ):ℂ) (phaseRate (z s) D.a),
    rate_eq hs]

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.balance_d
