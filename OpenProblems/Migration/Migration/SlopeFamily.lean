import Migration.SlopeCompare
import Migration.SlopeShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

def anchored (r v x : ℝ) : ℝ := speed (C.position v) 0/r * curvature (C.position v) x

theorem anchored_periodic (per : C.period = period) (r : ℝ) {v : ℝ} (hv : v ∈ I) :
    Function.Periodic (anchored C r v) period := by
  have pp := C.periodic v hv
  rw [per] at pp
  intro x
  exact congrArg (fun z => speed (C.position v) 0/r*z)
    (curvature_periodic (C.position_slice_smooth hv) (C.immersion v hv) pp x)

/-- An abstract comparison theorem in the quotient by angular translations.
It applies to any constant-speed family, not just the elastic flow. -/
theorem family_change (per : C.period = period) {r a b : ℝ} (rp : 0 < r)
    (ab : a ≤ b) (sub : Icc a b ⊆ I)
    (un : ∀ v ∈ I, ∀ x, speed (C.position v) x = speed (C.position v) 0)
    {B : ℝ → ℝ} (diff : ∀ v ∈ I, DifferentiableAt ℝ B v)
    (control : ∀ v ∈ I, ∃ M h : ℝ, 0 ≤ M ∧
      JacobiBounds (C.position v) (C.frameNormal v) r (speed (C.position v) 0) M h ∧
      (2 + period/2*r*2)*(r*2*M/speed (C.position v) 0) +
        (2*M/h^5 + (r*2)^2*(2*M/h))/(speed (C.position v) 0*r) ≤ deriv B v) :
    Shifted (anchored C r b) (anchored C r a) (B b - B a) := by
  obtain ⟨θ,_,slope⟩ := origin C ab sub
  let Y := fun x v => anchored C r v (x+θ v)
  have change_bound (x : ℝ) : |Y x b-Y x a| ≤ B b-B a := by
    apply compare_change ab
    intro v hv
    have mem := sub hv
    have rate := C.speed_time_hasDerivAt mem 0
    obtain ⟨M,h,nn,j,cost⟩ := control v mem
    have df := shift_rate C mem (k:=r) rate (un v mem) (slope v hv) x
    exact ⟨df.differentiableAt,diff v mem,(shifted_estimate C mem per rate un (slope v hv)
      rp nn j.curve.bend j.curve.grad j.rms j.value j.second x).trans cost⟩
  refine ⟨θ a - θ b,fun x => ?_⟩
  have z := change_bound (x-θ b)
  unfold Y at z
  rw [sub_add_cancel,show x-θ b+θ a = x+(θ a-θ b) by ring] at z
  exact z

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.anchored_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.family_change
