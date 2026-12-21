import Migration.Carrier.SecantLift

/-! # The tangent turns by twice the change of the chord angle at any support point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}
variable {A : ℝ × ℝ → ℝ}

theorem Lift.support (k : Lift X A) (p : Embedded X) (s : ∀ y, (X x).re ≤ (X y).re) :
    A (x,2*π) - A (x,0) = π ∨ A (x,2*π) - A (x,0) = -π := by
  let _ : PreconnectedSpace cell := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f := fun h : cell => A (x,h.val)
  let g := fun h : cell => (secant X x h.val).arg
  have c : Continuous f := k.cont.comp (continuous_const.prodMk continuous_subtype_val)
  have w : Continuous (fun t : cell => secant X x t.val) :=
    (secant_cont p).comp ((continuous_const (y:=x)).prodMk continuous_subtype_val)
  have d : Continuous g := continuous_iff_continuousAt.mpr fun h =>
    (Complex.continuousAt_arg (single_chart p s h.property)).comp
      (f:=fun t : cell => secant X x t.val) w.continuousAt
  have e (h : cell) : (f h : Angle) - (g h : Angle) = 0 :=
    sub_eq_zero.mpr (k.angle x h.val h.property)
  have z := lift_difference c d e ⟨2*π,right_mem_Icc.mpr period_pos.le⟩
    ⟨0,left_mem_Icc.mpr period_pos.le⟩
  dsimp only [f,g] at z
  rcases half_turn p s with j|j
  · left; linarith
  right; linarith

theorem Lift.double (k : Lift X A) (p : Embedded X) (x y : ℝ) :
    A (x+2*π,0) - A (x,0) = 2*(A (y,2*π)-A (y,0)) := by
  have d := k.reverse p x y (right_mem_Icc.mpr period_pos.le)
  have c := k.reverse p x y (left_mem_Icc.mpr period_pos.le)
  rw [sub_self] at d
  rw [add_zero,sub_zero] at c
  linarith

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.Lift.support
#print axioms MigrationGeometry.Carrier.Degree.Lift.double
