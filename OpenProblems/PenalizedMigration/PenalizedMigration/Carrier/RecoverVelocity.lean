import PenalizedMigration.Carrier.RecoverRadius

/-! # Compare the material velocity with the reconstructed translation and shape change -/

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
variable {c : ℝ → ℝ}

theorem Gauge.read_normal (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    NativeGauge.radius D t ^ 3 * D.frameNormal t x = normalRate (theta D a t) x := by
  have w := (geometric_frame (γ:=D.position t) (p.smooth u i) (NativeGauge.radius_pos D i)
    (fun y => (p.derivative u i y).deriv) x 0).2
  simp only [zero_mul,perpendicular,add_zero,sub_zero] at w
  rw [p.law t i,w]
  ring

theorem Gauge.frame_rate (p : Gauge D) (u : a ∈ J) (i : t ∈ J) (x : ℝ) :
    (NativeGauge.radius D t ^ 4) • D.velocity t x =
      (NativeGauge.radius D t:ℂ) * velocity (theta D a t) x := by
  have e : D.velocity t x = D.frameTangential t x • Flow.tangent (D.position t) x +
      D.frameNormal t x • Flow.normal (D.position t) x :=
    Flow.complex_unit_frame_decomposition (Flow.tangent_unit (D.immersion t i) x) _
  rw [e,Flow.normal,p.lift u i,velocity,← p.read_normal u i,← p.read_tangential u i,
    ← Complex.real_smul,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    ← mul_assoc,← mul_assoc]
  ring_nf

theorem Gauge.position_rate (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (k : Timing D a b h c)
    (j : t ∈ Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun s => D.position (c s) x)
      ((NativeGauge.radius D (c t):ℂ) * velocity (observed D a c t) x) t := by
  have v := k.inside p u i t
  have q : HasDerivAt (fun s => D.position s x) (D.velocity (c t) x) (c t) :=
    (((Flow.joint_smooth_time_slice (f:=D.position) D.joint_smooth x).contDiffAt
      (D.time_open.mem_nhds v)).differentiableAt (by simp)).hasDerivAt
  exact (q.scomp t (k.rate t j)).congr_deriv (p.frame_rate u v x)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.frame_rate
#print axioms MigrationGeometry.Carrier.Winding.Gauge.position_rate
