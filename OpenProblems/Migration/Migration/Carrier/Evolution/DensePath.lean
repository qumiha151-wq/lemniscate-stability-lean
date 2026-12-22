import Migration.Carrier.Evolution.PathNorm

/-! # Extend path operators with the sharp L¹ bound and transfer closed inequalities by density -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def extendPath (T : Paths a b →ₗ[ℂ] E) : Data a b →L[ℂ] E :=
  T.extendOfNorm (incl a b).toLinearMap

theorem extendPath_eq {T : Paths a b →ₗ[ℂ] E}
    (t : ∀ f, ‖T f‖ ≤ M * ‖incl a b f‖) (f : Paths a b) :
    extendPath T (incl a b f) = T f :=
  LinearMap.extendOfNorm_eq (f := T) (e := (incl a b).toLinearMap)
    (incl_dense a b) ⟨M,t⟩ f

theorem extendPath_norm {T : Paths a b →ₗ[ℂ] E}
    (u : 0 ≤ M) (t : ∀ f, ‖T f‖ ≤ M * ‖incl a b f‖) :
    ‖extendPath T‖ ≤ M :=
  LinearMap.opNorm_extendOfNorm_le (f := T) (e := (incl a b).toLinearMap)
    (incl_dense a b) u t

theorem dense_inequality {f g : Data a b → ℝ} (c : Continuous f) (r : Continuous g)
    (h : ∀ x, f (incl a b x) ≤ g (incl a b x)) (x : Data a b) :
    f x ≤ g x :=
  (incl_dense a b).induction_on x (p := fun y => f y ≤ g y)
    (isClosed_le c r) h

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem dense_identity {f g : Data a b → E} (c : Continuous f) (r : Continuous g)
    (h : ∀ x, f (incl a b x) = g (incl a b x)) (x : Data a b) :
    f x = g x :=
  (incl_dense a b).induction_on x (p := fun y => f y = g y)
    (isClosed_eq c r) h

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.extendPath_eq
#print axioms MigrationGeometry.Carrier.Evolution.extendPath_norm
#print axioms MigrationGeometry.Carrier.Evolution.dense_inequality
#print axioms MigrationGeometry.Carrier.Evolution.dense_identity
