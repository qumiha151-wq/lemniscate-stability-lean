import Migration.LabelUnique
import Migration.LabelFrame
import Migration.LabelPrimitive
import Migration.QuarterReferenceData

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun

open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial MaterialGauge GeometricRate ProjectedAngle
open AngleRecovery AngleRecovery.Parametric
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The half turn belongs to the raw phase, before removal of its mean direction. -/
def rawInitial (x : ℝ) := initialAngle x + Real.pi

theorem centreDir_initial {f : ℝ → ℝ → ℝ} {s : ℝ} (hf : f s = rawInitial) :
    centreDir f s = -discarded := by
  have turn (x : ℝ) : direction (rawInitial x) = -ExactInitial.field x := by
    simp [rawInitial,ExactInitial.field,direction,Complex.ofReal_add,
      add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  simp only [centreDir,hf,turn,intervalIntegral.integral_neg,mul_neg,
    discarded,ExactInitial.average,Complex.real_smul,Complex.ofReal_inv]

theorem label_zero : label 0 = 0 := by
  let D := folded initialFrame zero_le_one
  change uniformLabel D period 0 0 = 0
  have h : MaterialGauge.arc D 0 0 = 0 := by
    simp [MaterialGauge.arc,spatialPrimitive]
  rw [uniformLabel,mul_zero]
  simpa only [h] using invArc_arc D (mem_univ 0) 0

theorem label_slope (x : ℝ) :
    HasDerivAt label (launchRadius / speed curve (label x)) x := by
  rw [div_eq_inv_mul]
  exact uniformLabel_deriv (folded initialFrame zero_le_one) (mem_univ 0) period x

variable {Y : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} {f : ℝ → ℝ → ℝ}
  {r : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- The actual reference injection identifies the position, radius, labels
and the exact real lift of the angle, including its phase branch. -/
theorem frame_initial (p : Parametric.Frame Y ρ g f r L) {s : ℝ}
    (base : Y s 0 = curve 0) (scale : ρ s = 8) (mean : g s = -discarded)
    (raw : f s = rawInitial) :
    Y s = curve ∧ r s = launchRadius ∧ L s = label ∧ liftedPhase g f L s = phase := by
  have dy (x : ℝ) : HasDerivAt (Y s) (deriv curve x) x := by
    have h : HasDerivAt curve ((8:ℂ)*(direction (rawInitial x)-(-discarded))) x :=
      reflected_deriv ((raw_smooth referenceModes).differentiable (by simp)) discarded center x
    rw [h.deriv]
    simpa only [scale,mean,raw,Complex.ofReal_ofNat] using p.vel s x
  have start : Y s = curve := by
    funext x
    have i : IntervalIntegrable (deriv curve) volume 0 x :=
      (curve_smooth.continuous_deriv (by simp)).intervalIntegrable ..
    have eq := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dy y) i).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (curve_smooth.differentiable (by simp) y).hasDerivAt) i)
    rw [base] at eq
    exact sub_left_inj.mp eq
  have sp : projectedSpeed ρ g f s = speed curve := by
    rw [← start]
    exact funext fun x => (p.speed_eq s x).symm
  have length : r s * period = launchRadius * period := by
    rw [p.length,sp,launchRadius,div_mul_cancel₀ _ period_pos.ne']
  have slope (x : ℝ) : HasDerivAt (L s) (r s / speed curve (L s x)) x := by
    rw [← sp]
    exact p.slope s x
  obtain ⟨radius,lab⟩ := same_labels (Flow.speed_smooth curve_smooth ExactInitial.regular).continuous
    (Flow.speed_pos ExactInitial.regular) (p.zero s) label_zero slope label_slope length
  refine ⟨start,radius,lab,?_⟩
  rw [liftedPhase,mean,raw,lab]
  rfl

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun

#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.centreDir_initial
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.label_zero
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.label_slope
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.frame_initial
