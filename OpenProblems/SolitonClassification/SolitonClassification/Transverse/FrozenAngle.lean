import SolitonClassification.Transverse.PastDecay

/-! # The continuous lift of a frozen incoming orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport FrozenStress

namespace LaunchData

variable {q : ℝ} {a : Phase} (d : LaunchData q a)

def angle (x : ℝ) := arcsin (d.orbit.f 0)+(∫ t in (0:ℝ)..x,d.orbit.k t)

theorem angle_d (x : ℝ) : HasDerivAt d.angle (d.orbit.k x) x := by
  have b := continuous_iff_continuousAt.mpr (fun t => (d.orbit.dk t).continuousAt)
  exact (intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable 0 x)
    (b.stronglyMeasurableAtFilter _ _) (b.continuousAt)).const_add _

theorem first_angle : d.angle 0 = arcsin (d.orbit.f 0) := by simp [angle]

theorem angle_start : sin (d.angle 0) = d.orbit.f 0 ∧ cos (d.angle 0) = d.orbit.g 0 := by
  have z := d.small le_rfl
  have a := abs_le.mp z.2.2.1
  rw [d.first_angle,sin_arcsin (by linarith) (by linarith),cos_arcsin,
    show 1-d.orbit.f 0^2=d.orbit.g 0^2 by linarith only [Quiet.circle d.orbit 0],
    Real.sqrt_sq (by linarith only [z.2.2.2])]
  exact ⟨rfl,rfl⟩

theorem angle_frame (x : ℝ) :
    d.orbit.f x=sin (d.angle x) ∧ d.orbit.g x=cos (d.angle x) := by
  let e (s : ℝ) := (d.orbit.f s-sin (d.angle s))^2+(d.orbit.g s-cos (d.angle s))^2
  have u (s) : HasDerivAt e 0 s := by
    apply ((((d.orbit.f_hasDerivAt s).sub (d.angle_d s).sin).pow 2).add
      (((d.orbit.g_hasDerivAt s).sub (d.angle_d s).cos).pow 2)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have h := is_const_of_deriv_eq_zero (f:=e) (fun s => (u s).differentiableAt)
    (fun s => (u s).deriv) x 0
  unfold e at h
  rw [d.angle_start.1,d.angle_start.2,sub_self,sub_self] at h
  constructor <;> nlinarith only [h,sq_nonneg (d.orbit.f x-sin (d.angle x)),
    sq_nonneg (d.orbit.g x-cos (d.angle x))]

end LaunchData

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.LaunchData.angle_frame
