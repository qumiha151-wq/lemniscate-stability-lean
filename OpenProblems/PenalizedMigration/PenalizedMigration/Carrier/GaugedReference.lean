import PenalizedMigration.Carrier.ReferenceClock

/-! # A classical equal-speed immersion furnishes the required free reference in its own winding class -/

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

def observed (D : Flow.SmoothPeriodicImmersion J) (a : ℝ) (c : ℝ → ℝ) (t : ℝ) :=
  theta D a (c t)

theorem Gauge.reference (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (k : Timing D a b h c) :
    Reference h (rotation D a) (observed D a c) := by
  have j := k.inside p u i
  refine ⟨fun t => p.smooth u (j t),fun t => p.jump u (j t),fun n => ?_,?_⟩
  · exact (p.jets u n).continuousOn.comp_continuous
      ((k.cont.comp continuous_fst).prodMk continuous_snd) (fun _ => ⟨j _,mem_univ _⟩)
  intro t e x
  have v : DifferentiableAt ℝ (fun s => theta D a s x) (c t) :=
    (MaterialAngle.angle_time D p.conn u (j t) (argument D a) x).differentiableAt
  have z := NativeGauge.native_angle D p.law p.uniform (theta D a) (fun _ d => p.lift u d)
    (j t) x ((p.smooth u (j t)).of_le (by decide)) v (k.rate t e)
  rw [p.primitive (j t) (p.smooth u (j t)) (p.lift u (j t))] at z
  exact z

theorem Gauge.deform (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b) :
    ∃ n : ℤ, ∃ h c A M, rotation D a = n ∧ Timing D a b h c ∧
      Family h n (observed D a c) A M := by
  obtain ⟨n,e⟩ := p.integer u
  obtain ⟨h,c,k⟩ := p.timing u i j
  obtain ⟨A,M,g⟩ := (p.reference u i k).deform k.pos
  exact ⟨n,h,c,A,M,e,k,e ▸ g⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.reference
#print axioms MigrationGeometry.Carrier.Winding.Gauge.deform
