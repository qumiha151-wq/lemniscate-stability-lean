import Migration.Carrier.CellVariation

/-! # The pointwise difference from the Jacobi form is a total derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def firstFlux (s : ℝ) := k s * V.u s - p s * V.v s
def secondFlux (s : ℝ) :=
  V.u s * V.w s - V.v s * V.z s + 3/2 * k s ^2 * V.v s * V.u s -
    3 * k s * p s * V.v s ^2

theorem firstFlux_d (s : ℝ) : HasDerivAt V.firstFlux (V.density1 0 s) s := by
  apply (((k_d s).mul (V.du s)).sub ((p_d s).mul (V.dv s))).congr_deriv
  simp [density1,det,det1,factor,factor1,speed1,metric,metric1,aa]
  ring

theorem hessian_density (s : ℝ) :
    V.density2 0 s = V.w s ^2 + 4*k s^2*V.v s*V.w s + k s^4*V.v s ^2 +
      3/2*k s^2*V.u s ^2 + 2*k s*p s*V.v s*V.u s := by
  simp [density2,det,det1,detD,factor,factor1,factor2,speed2,speed1,
    metric,metric1,metric2,det2,ax,aa]
  ring

theorem secondFlux_d (s : ℝ) :
    HasDerivAt V.secondFlux (V.density2 0 s - V.v s * V.J s) s := by
  apply (((((V.du s).mul (V.dw s)).sub ((V.dv s).mul (V.dz s))).add
    (((((k_d s).pow 2).const_mul (3/2)).mul (V.dv s)).mul (V.du s))).sub
      ((((k_d s).const_mul 3).mul (p_d s)).mul ((V.dv s).pow 2))).congr_deriv
  simp only [V.hessian_density,J,Nat.cast_ofNat,Pi.pow_apply,Pi.mul_apply]
  ring

theorem hessian_period (h : Function.Periodic V.v (2*π)) :
    Function.Periodic V.firstFlux (2*π) ∧ Function.Periodic V.secondFlux (2*π) := by
  have u := periodic_d V.dv h
  have w := periodic_d V.du u
  have z := periodic_d V.dw w
  constructor
  · intro s; simp only [firstFlux,h s,u s,k_period s,p_period s]
  intro s
  simp only [secondFlux,h s,u s,w s,z s,k_period s,p_period s]

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.firstFlux_d
#print axioms MigrationGeometry.Carrier.Jet.secondFlux_d
