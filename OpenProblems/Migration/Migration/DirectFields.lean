import Migration.DirectIdentity

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace ModelField

variable {k : ℝ}

def fromAngle {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (kp : 0 < k) (n : ℕ) : ModelField k where
  val := rootJet k f n
  grad := rootJet k f (n+1)
  rate x := by
    apply ((diff_jet sm n x).div_const (k^n)).congr_deriv
    unfold rootJet
    rw [pow_succ]
    field_simp
  cont := (smooth_jet sm (n+1)).div_const _
  per x := by unfold rootJet; rw [periodic_jet per n x]

theorem continuous_val (u : ModelField k) : Continuous u.val :=
  continuous_iff_continuousAt.mpr fun x => (u.rate x).continuousAt

def nullField (k : ℝ) : ModelField k where
  val := fun _ => 0
  grad := fun _ => 0
  rate x := by simpa only [mul_zero] using hasDerivAt_const x (0:ℝ)
  cont := continuous_const
  per := fun _ => rfl

def offset (u : ModelField k) (d : ℝ) : ModelField k where
  val x := 5/4*(u.val x)^2+d
  grad x := 5/2*u.val x*u.grad x
  rate x := by
    apply ((((u.rate x).pow 2).const_mul (5/4)).add_const d).congr_deriv
    norm_num
    ring
  cont := (continuous_const.mul u.continuous_val).mul u.cont
  per x := by dsimp only; rw [u.per x]

def paired (u t : ModelField k) : ModelField k where
  val x := u.val x * t.val x
  grad x := u.grad x * t.val x + u.val x * t.grad x
  rate x := by
    apply ((u.rate x).mul (t.rate x)).congr_deriv
    ring
  cont := (u.cont.mul t.continuous_val).add (u.continuous_val.mul t.cont)
  per x := by dsimp only; rw [u.per x,t.per x]

end ModelField

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.ModelField.fromAngle
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.ModelField.continuous_val
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.ModelField.offset
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.ModelField.paired
