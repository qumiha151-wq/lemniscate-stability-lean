import PenalizedMigration.Carrier.RecoverVelocity

/-! # Recovery at every parameter value preserves absolute position including the translation -/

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
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

variable (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (k : Timing D a b h c)
    (f : Family h m (observed D a c) A M)
include p u i k f

omit i f in
theorem Gauge.initial (x : ℝ) :
    HasDerivAt (D.position a) ((NativeGauge.radius D a:ℂ)*direction (observed D a c 0 x)) x := by
  rw [observed,k.start]
  exact p.derivative u u x

theorem Gauge.recover_position (j : t ∈ Icc 0 h) :
    nativeX (D.position a 0) (NativeGauge.radius D a) (observed D a c) t =
      D.position (c t) := by
  let b₀ := D.position a 0
  let r := NativeGauge.radius D a
  rw [← f.plane_free b₀ r j]
  funext x
  have l := (f.position_cont b₀ r 0).comp
    (continuousOn_id.prodMk (continuousOn_const (c:=x)))
    (show MapsTo (fun s => (s,x)) (Icc 0 h) (Icc 0 h ×ˢ (univ : Set ℝ)) from
      fun _ v => ⟨v,mem_univ x⟩)
  have q : Continuous (fun s => D.position (c s) x) :=
    (Flow.joint_smooth_time_slice (f:=D.position) D.joint_smooth x).continuousOn.comp_continuous
      k.cont (fun s => k.inside p u i s)
  apply same_path (f:=fun s => plane b₀ r (A 0) (M 0) s x) l q.continuousOn _ _ j
  · rw [f.same_start r 0 (p.initial u k),k.start]
  intro s d
  refine ⟨_,?_,p.position_rate u i k d x⟩
  apply (f.plane_rate b₀ r 0 d x).congr_deriv
  obtain ⟨v,w⟩ := f.free s (Ioo_subset_Icc_self d)
  rw [p.recover_radius u i k f (Ioo_subset_Icc_self d),v,w,motion_free]

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.initial
#print axioms MigrationGeometry.Carrier.Winding.Gauge.recover_position
