import Migration.Carrier.SpectralGap

/-! # Green identity and symmetry of the periodic Jacobi form -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}


def bracket (W : Jet) (s : ℝ) :=
  V.v s * W.z s - V.u s * W.w s + V.w s * W.u s - V.z s * W.v s +
    5/2 * (k s)^2 * (V.v s * W.u s - V.u s * W.v s)

theorem bracket_d (W : Jet) (s : ℝ) :
    HasDerivAt (V.bracket W) (V.v s * W.J s - V.J s * W.v s) s := by
  apply ((((((V.dv s).mul (W.dz s)).sub ((V.du s).mul (W.dw s))).add
    ((V.dw s).mul (W.du s))).sub ((V.dz s).mul (W.dv s))).add
    ((((k_d s).pow 2).const_mul (5/2)).mul (((V.dv s).mul (W.du s)).sub
      ((V.du s).mul (W.dv s))))).congr_deriv
  simp only [J,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat]
  ring

theorem green (W : Jet) :
    moment V.v W.J - moment V.J W.v = V.bracket W (2*π) - V.bracket W 0 := by
  unfold moment
  rw [← prim_eq (V.bracket_d W) ((V.cv.mul W.cJ).sub (V.cJ.mul W.cv))]
  exact (intervalIntegral.integral_sub ((V.cv.mul W.cJ).intervalIntegrable _ _)
    ((V.cJ.mul W.cv).intervalIntegrable _ _)).symm

theorem symmetric {W : Jet} (u : Function.Periodic V.v (2*π))
    (v : Function.Periodic W.v (2*π)) : moment V.v W.J = moment W.v V.J := by
  have i := periodic_d V.dv u
  have j := periodic_d V.du i
  have l := periodic_d V.dw j
  have x := periodic_d W.dv v
  have y := periodic_d W.du x
  have z := periodic_d W.dw y
  have q : Function.Periodic (V.bracket W) (2*π) := fun s => by
    simp only [bracket,k_period s,u s,v s,i s,j s,l s,x s,y s,z s]
  rw [moment_comm W.v,← sub_eq_zero,V.green W,sub_eq_zero]
  simpa only [zero_add] using q 0

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.green
#print axioms MigrationGeometry.Carrier.Jet.symmetric
