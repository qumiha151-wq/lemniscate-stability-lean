import Migration.ProjectedAngleError
import Migration.ReferenceSlopeBounds
import Migration.ReferenceArclengthCertified
import Migration.GeometricClockRecovery

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided ProjectedAngle

variable {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b)

def launchPhase (x:ℝ):=corrected (-discarded) (initialAngle
  (uniformLabel (folded D ab.le) PhysicalModes.period 0 x)+Real.pi)

private theorem closure_ratio : ‖-discarded‖/(1-‖-discarded‖)≤2/(10:ℝ)^33:=by
  rw [norm_neg]
  apply (div_le_iff₀ (sub_pos.mpr discarded_lt_one)).mpr
  linarith only [discarded_le_1296e36]

theorem launch_phase_bounds (per:D.period=PhysicalModes.period) (start:D.position a=curve)
    {x:ℝ} (hx:x∈Icc 0 PhysicalModes.period) :
    |launchPhase D ab x-(initialAngle x+Real.pi)|≤3/(10:ℝ)^29 ∧
    |deriv (launchPhase D ab) x-deriv initialAngle x|≤1/(10:ℝ)^26:=by
  let L:=uniformLabel (folded D ab.le) PhysicalModes.period 0
  let p:=initialAngle (L x)+Real.pi
  let u:=deriv (corrected (-discarded)) p
  let v:=rawSlope (L x)
  let w:=deriv L x
  have small:‖-discarded‖<1:=by simpa using discarded_lt_one
  obtain ⟨_,_,rate,shift⟩:=certified_initial_metric D ab per start x
  have px:|x|≤7:=by
    rw [abs_of_nonneg hx.1]
    apply hx.2.trans
    unfold PhysicalModes.period
    linarith only [Real.pi_lt_d4]
  have ds:|L x-x|≤21/(10:ℝ)^33:=by
    change |L x-x|≤_ at shift
    linarith only [shift,px]
  have dr:|w-1|≤3/(10:ℝ)^33:=rate.trans (by norm_num)
  have dw:|w|≤2:=by
    obtain ⟨ml,mh⟩:=abs_le.mp dr
    exact abs_le.mpr ⟨by linarith only [ml],by linarith only [mh]⟩
  have hpos:= (corrected_error small p).trans closure_ratio
  have hu:|u-1|≤2/(10:ℝ)^33:=(corrected_slope_error small p).trans closure_ratio
  have hv:|v|≤1200:=slope_bound _
  have da:|initialAngle (L x)-initialAngle x|≤1200*(21/(10:ℝ)^33):=
    (angle_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ds (by norm_num))
  have db:|v-rawSlope x|≤250000*(21/(10:ℝ)^33):=
    (slope_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ds (by norm_num))
  constructor
  · change |corrected (-discarded) p-(initialAngle x+Real.pi)|≤_
    have tr:=abs_sub_le (corrected (-discarded) p) p (initialAngle x+Real.pi)
    have mid:p-(initialAngle x+Real.pi)=initialAngle (L x)-initialAngle x:=by dsimp [p];ring
    rw [mid] at tr
    linarith only [tr,hpos,da]
  have dl:HasDerivAt L w x:=(uniformLabel_deriv (folded D ab.le) (mem_univ 0)
    PhysicalModes.period x).differentiableAt.hasDerivAt
  have dp:=((angle_deriv (L x)).comp x dl).add_const Real.pi
  have d:HasDerivAt (launchPhase D ab) (u*(v*w)) x:=
    ((differentiable_corrected small p).hasDerivAt).comp x dp
  rw [d.deriv,(angle_deriv x).deriv]
  have s₁:|(u-1)*v*w|≤(2/(10:ℝ)^33)*1200*2:=by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by positivity)) dw (abs_nonneg _) (by positivity)
  have s₂:|v*(w-1)|≤1200*(3/(10:ℝ)^33):=by
    rw [abs_mul]; exact mul_le_mul hv dr (abs_nonneg _) (by norm_num)
  have eq:u*(v*w)-rawSlope x=(u-1)*v*w+v*(w-1)+(v-rawSlope x):=by ring
  rw [eq]
  have tr:=abs_add_le ((u-1)*v*w+v*(w-1)) (v-rawSlope x)
  have tr':=abs_add_le ((u-1)*v*w) (v*(w-1))
  linarith only [tr,tr',s₁,s₂,db]

/-- Equality with the actual normalized phase on the initial slice of
    any smooth forward realization of the reference curve. -/
theorem realization_phase_zero (R:Realization D ab
    (fun z=>corrected (-discarded) (initialAngle z+Real.pi))) : R.phaseAt 0=launchPhase D ab:=by
  funext x
  rw [R.phase_eq ⟨le_rfl,R.positive.le⟩,R.initial_angle]
  rfl

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.launch_phase_bounds
