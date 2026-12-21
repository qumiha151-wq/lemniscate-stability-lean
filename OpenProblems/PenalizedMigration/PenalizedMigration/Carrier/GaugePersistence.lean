import PenalizedMigration.Carrier.RecoverClock

/-! # Uniform persistence of an actual free trajectory on every compact interior interval -/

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

theorem Gauge.stable (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b) :
    Stable (b-a) (fun s => D.position (a+s)) := by
  obtain ⟨d,q,l⟩ := ((show ∀ᶠ d in 𝓝[>] b, d ∈ J from
    mem_nhdsWithin_of_mem_nhds (D.time_open.mem_nhds i)).and
    (show ∀ᶠ d in 𝓝[>] b, b < d from self_mem_nhdsWithin)).exists
  obtain ⟨n,h,c,A,M,_,k,f⟩ := p.deform u q (j.trans l)
  have v := NativeGauge.radius_pos D u
  apply f.stable k.pos ⟨n,rfl⟩ v _ _ (sub_pos.mpr j)
  · rw [p.recover_time u q k f (right_mem_Icc.mpr k.pos.le),k.finish]
    exact sub_lt_sub_right l _
  · intro s y
    have z : a+s ∈ Icc a d := ⟨le_add_of_nonneg_right y.1,by linarith [y.2]⟩
    obtain ⟨t,m,e,g⟩ := p.observation u q k f z
    exact ⟨t,m,by rw [e,add_sub_cancel_left],by rw [add_zero]; exact g⟩
  · rw [add_zero,← p.per]
    exact D.periodic a u
  · rw [add_zero]
    exact p.initial u k

theorem Gauge.approximation (p : Gauge D) (u : a ∈ J) (i : b ∈ J) (j : a < b) :
    Gap.Penalty.Approximation (b-a) (D.position a) (D.position b) := by
  simpa only [add_zero,add_sub_cancel] using (p.stable u i j).terminal (sub_pos.mpr j)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Gauge.stable
#print axioms MigrationGeometry.Carrier.Winding.Gauge.approximation
