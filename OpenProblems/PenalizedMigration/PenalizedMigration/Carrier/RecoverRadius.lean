import PenalizedMigration.Carrier.GaugeReadout

/-! # Recover the physical scale directly by comparing logarithmic derivatives -/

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

theorem Gauge.recover_radius (j : t ∈ Icc 0 h) :
    scaleR (NativeGauge.radius D a) (A 0) (M 0) t = NativeGauge.radius D (c t) := by
  let r := NativeGauge.radius D a
  let R := scaleR r (A 0) (M 0)
  have l := k.inside p u i
  have sr : ∀ x, 0 < R x := scale_pos (NativeGauge.radius_pos D u) _ _
  have dr : ∀ x, 0 < NativeGauge.radius D (c x) := fun x => NativeGauge.radius_pos D (l x)
  have cont : Continuous (fun x => NativeGauge.radius D (c x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (NativeGauge.radius_hasDerivAt D _ (l x)).continuousAt.comp k.cont.continuousAt
  apply Real.log_injOn_pos (sr t) (dr t)
  apply same_path ((f.scale_cont r 0).log fun x _ => (sr x).ne')
    (cont.continuousOn.log fun x _ => (dr x).ne') _ _ j
  · rw [k.start,scale_start]
  intro x d
  refine ⟨_,?_,NativeGauge.log_radius_native D p.law p.uniform (l x) rfl (k.rate x d)⟩
  apply ((f.scale_rate r 0 d).log (sr x).ne').congr_deriv
  obtain ⟨v,w⟩ := f.free x (Ioo_subset_Icc_self d)
  rw [Charge.drift,w,zero_mul,add_zero,v,p.read_stress u (l x),p.mean,observed]
  field_simp [(show scaleR r (A 0) (M 0) x ≠ 0 from (sr x).ne')]

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.recover_radius
