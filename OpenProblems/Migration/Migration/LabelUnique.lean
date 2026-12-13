import Migration.LabelInverse
import Migration.ContinuationOrbit
import Migration.VariationScheduleBase

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate

namespace Parametric

/-- The cumulative arclength coordinate straightens each label map.
Equal period lengths and a common origin therefore determine the same labels. -/
theorem same_labels {v L M : ℝ → ℝ} {r R : ℝ} (cv : Continuous v) (pos : ∀ x, 0 < v x)
    (lz : L 0 = 0) (mz : M 0 = 0) (dl : ∀ x, HasDerivAt L (r / v (L x)) x)
    (dm : ∀ x, HasDerivAt M (R / v (M x)) x) (len : r * period = R * period) :
    r = R ∧ L = M := by
  have eq : r = R := mul_right_cancel₀ period_pos.ne' len
  subst R
  refine ⟨rfl, ?_⟩
  let S (y : ℝ) := ∫ x in (0:ℝ)..y, v x
  have d (y : ℝ) : HasDerivAt S (v y) y :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 y)
      cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have inc : StrictMono S := strictMono_of_deriv_pos (fun y => by rw [(d y).deriv]; exact pos y)
  have straight (q : ℝ → ℝ) (z : q 0 = 0) (dq : ∀ y, HasDerivAt q (r / v (q y)) y)
      (x : ℝ) : (∫ _y in (0:ℝ)..x, r) = S (q x) - S 0 := by
    have dc (y : ℝ) : HasDerivAt (S ∘ q) r y := by
      apply ((d (q y)).comp y (dq y)).congr_deriv
      field_simp [(pos (q y)).ne']
    simpa only [Function.comp_apply,z] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
        (fun y _ => dc y) (continuous_const.intervalIntegrable ..)
  funext x
  apply inc.injective
  linarith only [straight L lz dl x, straight M mz dm x]

end Parametric

namespace CompleteOrbit

variable {γ : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ} {X Y : ℝ → ℝ → ℂ} {A B : ℝ → ℝ → ℝ}

/-- Both complete orbits contain the same native path reaching each
prescribed positive time. At zero the slab initial condition suffices. -/
theorem position_unique (p : CompleteOrbit γ r f X A) (q : CompleteOrbit γ r f Y B)
    (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (hr : 0 < r) (cl : ClosedAngle r f) {t : ℝ} (ht : 0 ≤ t) : X t = Y t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    exact (p.motion 1 zero_lt_one).2.1.trans (q.motion 1 zero_lt_one).2.1.symm
  obtain ⟨k, θ, hk, path, start, reach⟩ := launch_to_time pf sf hr cl h
  have kp : 0 < k := (path.clock_strict hr).lt_iff_lt.mp (by rwa [runTime_zero, reach])
  rw [← reach]
  exact (p.realize kp path start k ⟨hk,le_rfl⟩).trans
    (q.realize kp path start k ⟨hk,le_rfl⟩).symm

theorem position_unique_of_velocity (p : CompleteOrbit γ r f X A) (q : CompleteOrbit γ r f Y B)
    (pg : Function.Periodic γ period) (hr : 0 < r)
    (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ x, HasDerivAt γ ((r:ℂ) * direction (f x)) x) {t : ℝ} (ht : 0 ≤ t) :
    X t = Y t := by
  refine p.position_unique q pf sf hr ?_ ht
  have c : Continuous (fun x => (r:ℂ) * direction (f x)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp sf.continuous).mul continuous_const))
  unfold ClosedAngle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => vel x)
    (c.intervalIntegrable ..)]
  exact sub_eq_zero.mpr (by simpa only [zero_add] using pg 0)

end CompleteOrbit

end MigrationGeometry.RestartDuhamel.AngleRecovery

#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.same_labels
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.CompleteOrbit.position_unique
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.CompleteOrbit.position_unique_of_velocity
