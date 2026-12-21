import Migration.Carrier.SupportedSecant
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle

/-! # Lift directions of a nonvanishing complex field on the plane -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat

theorem circle_cover : IsCoveringMap ((↑) : ℝ → Angle) :=
  AddCircle.isCoveringMap_coe (2*π)

theorem real_argument {Z : ℝ × ℝ → ℂ} (c : Continuous Z) (p : ∀ x, Z x ≠ 0) :
    ∃ A : ℝ × ℝ → ℝ, Continuous A ∧ ∀ z, (A z : Angle) = (Z z).arg := by
  let f : C(ℝ × ℝ, Angle) := ⟨fun z => (Z z).arg,continuous_iff_continuousAt.mpr fun z =>
    (Complex.continuousAt_arg_coe_angle (p z)).comp c.continuousAt⟩
  obtain ⟨A,⟨_,e⟩,_⟩ := circle_cover.existsUnique_continuousMap_lifts f (0,0) (Z (0,0)).arg rfl
  exact ⟨A,A.continuous,fun z => congrFun e z⟩

theorem lift_difference {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    {f g : U → ℝ} (d : Continuous f) (e : Continuous g) {u : Angle}
    (h : ∀ x, (f x : Angle) - (g x : Angle) = u) (x y : U) :
    f x - g x = f y - g y := by
  have k : (f-g) = fun _ => f y - g y := by
    apply circle_cover.eq_of_comp_eq (d.sub e) continuous_const _ y rfl
    funext z
    simp only [Function.comp_apply,Pi.sub_apply,Angle.coe_sub,h]
  exact congrFun k x

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.real_argument
#print axioms MigrationGeometry.Carrier.Degree.lift_difference
