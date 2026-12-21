import PenalizedMigration.Carrier.IntegralWinding

/-! # Use the inverse fourth-power arclength clock without extending the physical solution -/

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

structure Timing (D : Flow.SmoothPeriodicImmersion J) (a b h : ℝ) (c : ℝ → ℝ) : Prop where
  pos : 0 < h
  cont : Continuous c
  range : ∀ t, c t ∈ Icc a b
  start : c 0 = a
  finish : c h = b
  rate : ∀ t ∈ Ioo 0 h, HasDerivAt c (NativeGauge.radius D (c t)^4) t

theorem Gauge.timing (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b) :
    ∃ h c, Timing D a b h c := by
  obtain ⟨e,z,k,l,g,r,s⟩ := MaterialClock.exists_inverse D p.conn u i j
  let h := MaterialClock.elapsed D a b
  let c := fun t => z (projIcc 0 h e.le t)
  have eq {t : ℝ} (d : t ∈ Icc 0 h) : c t = z t := by unfold c; rw [projIcc_of_mem _ d]
  refine ⟨h,c,e,k.comp (continuous_subtype_val.comp continuous_projIcc),fun t =>
    (r _ (projIcc 0 h e.le t).property).1,?_,?_,?_⟩
  · exact (eq (left_mem_Icc.mpr e.le)).trans l
  · exact (eq (right_mem_Icc.mpr e.le)).trans g
  intro t d
  rw [eq (Ioo_subset_Icc_self d)]
  apply (s t d).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds d] with v f
  exact eq (Ioo_subset_Icc_self f)

theorem Timing.inside (k : Timing D a b h c) (p : Gauge D) (u : a ∈ J)
    (i : b ∈ J) (t : ℝ) : c t ∈ J := p.conn.out u i (k.range t)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.timing
