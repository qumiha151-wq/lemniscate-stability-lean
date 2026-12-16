import Migration.FlowTurnBound

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Code
variable (u : Code)

theorem mass_pos (x : ℝ) : 0 < mass u.h u.v x :=
  mul_pos (pow_pos (u.pos x) 3) (by positivity)

theorem monotone : StrictMono (label u.h u.v) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(dlabel u.h u.v x).deriv]
  exact u.mass_pos x

theorem onto : Function.Surjective (label u.h u.v) := by
  let f := fun x => label u.h u.v x - u.lower^3 * Real.arsinh x
  have d (x : ℝ) : HasDerivAt f
      (mass u.h u.v x - u.lower^3 * (Real.sqrt (1+x^2))⁻¹) x :=
    (dlabel u.h u.v x).sub ((Real.hasDerivAt_arsinh x).const_mul _)
  have e : Monotone f := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) fun x => by
    rw [(d x).deriv]
    exact sub_nonneg.mpr (u.density x)
  intro y
  have h := pow_pos u.lower_pos 3
  let R := Real.sinh (|y|/u.lower^3)
  have r : 0 ≤ R := Real.sinh_nonneg_iff.mpr (by positivity)
  have eq : u.lower^3 * Real.arsinh R = |y| := by
    unfold R
    rw [Real.arsinh_sinh,mul_div_cancel₀ _ h.ne']
  have p := e r
  have n := e (neg_nonpos.mpr r)
  have zero : label u.h u.v 0 = 0 := Plane.Inverse.start _
  unfold f at p n
  rw [zero,Real.arsinh_zero,eq] at p
  rw [Real.arsinh_neg,mul_neg,eq,zero,Real.arsinh_zero] at n
  have z : y ∈ Icc (label u.h u.v (-R)) (label u.h u.v R) :=
    ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩
  have c : Continuous (label u.h u.v) :=
    continuous_iff_continuousAt.mpr fun x => (dlabel _ _ x).continuousAt
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self r) c.continuousOn z
  exact ⟨x,hx⟩

def order : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ u.monotone u.onto
def coord := u.order.symm

theorem inverse (x : ℝ) : label u.h u.v (u.coord x) = x := u.order.apply_symm_apply x
theorem forward (x : ℝ) : u.coord (label u.h u.v x) = x := u.order.symm_apply_apply x

theorem dc (a : ℝ) : HasDerivAt (fun x => u.coord x) (mass u.h u.v (u.coord a))⁻¹ a :=
  HasDerivAt.of_local_left_inverse u.coord.continuous.continuousAt (dlabel u.h u.v _)
    (u.mass_pos _).ne' (Eventually.of_forall u.inverse)
end Code

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Code.onto
#print axioms MigrationGeometry.Chart.Turn.Code.dc
