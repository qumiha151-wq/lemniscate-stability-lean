import Migration.Carrier.Evolution.DensePath

/-! # The oriented time integral defines a bounded operator from L¹ into continuous paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

def pathResponse (l : a ≤ b) (u : Continuous (Function.uncurry L)) (z : ℝ) :
    Paths a b →ₗ[ℂ] Paths a b where
  toFun f := ⟨fun t => response L z (liftPath l f) t,
    (response_cont u (liftPath_cont l f) z).comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact congrFun (response_add u (liftPath_cont l f) (liftPath_cont l g) z) t
  map_smul' r f := by
    ext t
    exact congrFun (response_mul L z r (liftPath l f)) t

def solveTime (l : a ≤ b) (u : Continuous (Function.uncurry L)) (z : ℝ) :
    Data a b →L[ℂ] Paths a b := extendPath (pathResponse l u z)

namespace KernelBound
variable (h : KernelBound d ν a b M L) (l : a ≤ b)
include h

theorem continuous_point (f : Paths a b) :
    ‖pathResponse l h.cont (start ν a b) f‖ ≤ M * ‖incl a b f‖ := by
  apply path_bound (mul_nonneg h.nn (norm_nonneg _))
  rw [incl_norm l]
  exact fun t => h.point (liftPath_cont l f) t.property

theorem solve_eq (f : Paths a b) :
    solveTime l h.cont (start ν a b) (incl a b f) = pathResponse l h.cont (start ν a b) f :=
  extendPath_eq (h.continuous_point l) f

theorem op_norm :
    ‖solveTime l h.cont (start ν a b)‖ ≤ M :=
  extendPath_norm h.nn (h.continuous_point l)

theorem solve_point (f : Data a b) :
    ‖solveTime l h.cont (start ν a b) f‖ ≤ M * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h.op_norm l) (norm_nonneg _))

end KernelBound

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.solve_eq
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.op_norm
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.solve_point
