import PenalizedMigration.Carrier.MeanZeroGauge

/-! # An actual tangent lift with time-independent angle increment, including nonzero winding -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open GeometricRate
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t : ℝ}

def argument (D : Flow.SmoothPeriodicImmersion J) (a : ℝ) :=
  (Flow.tangent (D.position a) 0).arg

def theta (D : Flow.SmoothPeriodicImmersion J) (a : ℝ) :=
  MaterialAngle.angle D a (argument D a)

def rotation (D : Flow.SmoothPeriodicImmersion J) (a : ℝ) :=
  (∫ s in (0:ℝ)..D.period, MaterialAngle.density D a s)/D.period

theorem anchor (u : a ∈ J) :
    Flow.tangent (D.position a) 0 = direction (argument D a) := by
  have q := Complex.norm_mul_exp_arg_mul_I (Flow.tangent (D.position a) 0)
  rw [Flow.tangent_unit (D.immersion a u),Complex.ofReal_one,one_mul] at q
  exact q.symm

theorem Gauge.lift (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    Flow.tangent (D.position t) x = direction (theta D a t x) :=
  MaterialAngle.angle_lifts D p.conn u (anchor u) i x

theorem Gauge.jump (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    theta D a t (x+period) = theta D a t x + rotation D a * period := by
  rw [← p.per,rotation,div_mul_cancel₀ _ D.period_pos.ne',add_comm (theta D a t x)]
  exact sub_eq_iff_eq_add.mp (MaterialAngle.angle_jump D p.conn u i _ x)

theorem Gauge.smooth (p : Gauge D) (u : a ∈ J) (i : t ∈ J) : ContDiff ℝ ∞ (theta D a t) :=
  Flow.joint_smooth_space_slice (f := theta D a) (MaterialAngle.angle_smooth D p.conn u _) i

theorem Gauge.jets (p : Gauge D) (u : a ∈ J) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv k (theta D a z.1) z.2)
      (J ×ˢ (univ : Set ℝ)) := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact MaterialAngle.angle_smooth D p.conn u _
  | succ k ih =>
    rw [show (fun z : ℝ × ℝ => iteratedDeriv (k+1) (theta D a z.1) z.2) =
        fun z => deriv (iteratedDeriv k (theta D a z.1)) z.2 by simp only [iteratedDeriv_succ]]
    exact Flow.joint_smooth_deriv_space D.time_open (f := fun s => iteratedDeriv k (theta D a s)) ih

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.lift
#print axioms MigrationGeometry.Carrier.Winding.Gauge.jump
#print axioms MigrationGeometry.Carrier.Winding.Gauge.jets
