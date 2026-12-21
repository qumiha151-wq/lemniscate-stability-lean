import Migration.Carrier.JacobiStress

/-! # An algebraic tangential component which stays regular at the inflections -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def tang (s : ℝ) :=
  (-p s * V.dK s + k s * V.B s/2 - (k s)^3 * V.u s/4)/stress^2

theorem pair (s : ℝ) : V.u s = V.rot s - k s * V.tang s := by
  unfold rot tang tx ty A
  have h := stress_pos
  field_simp
  linear_combination -8 * V.u s * stress_law s

theorem tang_d (s : ℝ) :
    HasDerivAt V.tang (k s*V.v s + V.dil s + k s/(2*stress^2)*V.J s) s := by
  apply (((((p_d s).neg.mul (V.dK_d s)).add (((k_d s).mul (V.B_d s)).div_const 2)).sub
    ((((k_d s).pow 3).mul (V.du s)).div_const 4)).div_const _).congr_deriv
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.cast_ofNat,dil,tx,ty,A,B,dK]
  have h := stress_pos
  field_simp
  linear_combination 16*k s*V.v s * stress_law s

def dx (s : ℝ) := V.tang s * tx s - V.v s * ty s
def dy (s : ℝ) := V.tang s * ty s + V.v s * tx s

theorem dx_d (s : ℝ) :
    HasDerivAt V.dx (V.dil s*tx s - V.rot s*ty s + k s*tx s/(2*stress^2)*V.J s) s := by
  apply (((V.tang_d s).mul (tx_d s)).sub ((V.dv s).mul (ty_d s))).congr_deriv
  rw [V.pair]
  ring

theorem dy_d (s : ℝ) :
    HasDerivAt V.dy (V.dil s*ty s + V.rot s*tx s + k s*ty s/(2*stress^2)*V.J s) s := by
  apply (((V.tang_d s).mul (ty_d s)).add ((V.dv s).mul (tx_d s))).congr_deriv
  rw [V.pair]
  ring

theorem project (s : ℝ) : V.v s = -ty s * V.dx s + tx s * V.dy s := by
  unfold dx dy
  linear_combination -V.v s * tangent_unit s

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.tang_d
#print axioms MigrationGeometry.Carrier.Jet.dx_d
#print axioms MigrationGeometry.Carrier.Jet.dy_d
