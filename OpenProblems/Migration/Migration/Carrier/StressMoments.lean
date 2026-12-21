import Migration.Carrier.Primitive

/-! # The two obstructions are the total linearized force -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def moment (g f : ℝ → ℝ) := prim (fun s => g s * f s) (2*π)
def Balanced (f : ℝ → ℝ) : Prop := moment ty f = 0 ∧ moment tx f = 0

theorem moment_from_deriv {u : ℝ}
    (d : ∀ s, HasDerivAt a (g s / u * f s) s) (cg : Continuous g) (cf : Continuous f)
    (q : Function.Periodic a (2*π)) (hu : u ≠ 0) : moment g f = 0 := by
  have e (s : ℝ) : HasDerivAt (fun s => u * a s) (g s * f s) s := by
    apply ((d s).const_mul u).congr_deriv
    field_simp
  unfold moment
  rw [prim_eq e (cg.mul cf),show a (2*π) = a 0 from by simpa using q 0,sub_self]

namespace Jet

theorem balanced (V : Jet) (q : Function.Periodic V.v (2*π)) : Balanced V.J := by
  have u := periodic_d V.dv q
  have w := periodic_d V.du u
  have z := periodic_d V.dw w
  constructor
  · refine moment_from_deriv V.dil_d ty_cont V.cJ ?_ (mul_pos two_pos stress_pos).ne'
    intro s
    simp only [dil,A,B,dK,k_period s,p_period s,tx_period s,ty_period s,q s,u s,w s,z s]
  refine moment_from_deriv V.rot_d tx_cont V.cJ ?_ stress_pos.ne'
  intro s
  simp only [rot,A,B,dK,k_period s,p_period s,tx_period s,ty_period s,q s,u s,w s,z s]

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.balanced
