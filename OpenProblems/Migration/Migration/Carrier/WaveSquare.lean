import Migration.Carrier.NormalJet

/-! # Square completion for the Jacobi quadratic form on a half period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def boundary (c s : ℝ) :=
  V.v s * V.z s - V.u s * V.w s + (k s)^2/2*V.v s*V.u s +
    3*k s*p s*(V.v s)^2 - c*(k s)^2*V.v s

def reduced (c s : ℝ) :=
  (V.w s+(k s)^2*V.v s)^2 - (k s)^2/2*(V.u s-c)^2 -
    2*k s*p s*V.v s*(V.u s-c)

theorem boundary_d (c s : ℝ) :
    HasDerivAt (V.boundary c) (V.v s*V.J s - (k s)^2/2*c^2 - V.reduced c s) s := by
  have a := V.dv s
  have b := V.du s
  have e := k_d s
  apply (((((a.mul (V.dz s)).sub (b.mul (V.dw s))).add
    ((((e.pow 2).div_const 2).mul a).mul b)).add
    (((e.const_mul 3).mul (p_d s)).mul (a.pow 2))).sub
    (((e.pow 2).const_mul c).mul a)).congr_deriv
  simp only [J,reduced,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat]
  ring

def pivot (c s : ℝ) := p s / k s * (V.u s-c)^2

def residual (c s : ℝ) := V.w s+(k s)^2*V.v s - p s/k s * (V.u s-c)

theorem pivot_d (c : ℝ) (h : k s ≠ 0) :
    HasDerivAt (V.pivot c) (V.reduced c s - (V.residual c s)^2) s := by
  apply (((p_d s).div (k_d s) h).mul (((V.du s).sub_const c).pow 2)).congr_deriv
  simp only [reduced,residual,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

def flux (c s : ℝ) := V.boundary c s + V.pivot c s

theorem flux_d (c : ℝ) (h : k s ≠ 0) :
    HasDerivAt (V.flux c) (V.v s*V.J s - (k s)^2/2*c^2 - (V.residual c s)^2) s := by
  apply ((V.boundary_d c s).add (V.pivot_d c h)).congr_deriv
  ring

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.flux_d
