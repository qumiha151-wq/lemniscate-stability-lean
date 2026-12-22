import Migration.Carrier.Evolution.TimeProduct

/-! # Multiplication is a bounded linear map in the time input -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b : ℝ}

def timeLinear (y : Paths a b) : Data a b →ₗ[ℂ] Data a b where
  toFun := timeProduct y
  map_add' f g := by
    apply Lp.ext
    filter_upwards [timeProduct_ae y (f+g), Lp.coeFn_add f g,
      Lp.coeFn_add (timeProduct y f) (timeProduct y g),timeProduct_ae y f,
      timeProduct_ae y g] with t u p r l k
    rw [u,p,r,Pi.add_apply,Pi.add_apply,k,l,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [timeProduct_ae y (z • f), Lp.coeFn_smul z f,
      Lp.coeFn_smul z (timeProduct y f),timeProduct_ae y f] with t u p r l
    rw [RingHom.id_apply,u,p,r,Pi.smul_apply,Pi.smul_apply,l,mul_smul_comm]

def timeMul (y : Paths a b) : Data a b →L[ℂ] Data a b :=
  (timeLinear y).mkContinuous ‖y‖ (timeProduct_norm y)

theorem timeMul_incl (y z : Paths a b) :
    timeMul y (incl a b z) = incl a b (y*z) := by
  have k (x : Paths a b) : ⇑(incl a b x) =ᵐ[timeMeasure a b] ⇑x :=
    ContinuousMap.coeFn_toAEEqFun _ x
  apply Lp.ext
  refine (timeProduct_ae y _).trans ?_
  filter_upwards [k z,k (y*z)] with t p q
  rw [p,q,ContinuousMap.mul_apply]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.timeMul
#print axioms MigrationGeometry.Carrier.Evolution.timeMul_incl
