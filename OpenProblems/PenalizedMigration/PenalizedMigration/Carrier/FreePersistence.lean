import PenalizedMigration.Carrier.RestoreLabels

/-! # Uniform small-penalty stability from arbitrary smooth material data, with all original labels -/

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
open Gap MaterialGauge
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t T γ : ℝ}
    {q : ℝ → ℝ} {F : ℝ → ℝ → ℂ}

theorem free_stability (e : D.period = period) (l : OrdConnected J)
    (v : D.HasElasticNormalVelocity) (u : a ∈ J) (i : b ∈ J) (j : a < b) :
    Stable (b-a) (fun s => D.position (a+s)) := by
  obtain ⟨C,d,z,f,k,_,r,y,_⟩ := normalized_interior D D.time_open (Subset.refl _) v l u
  have p : Gauge C := ⟨l,z,f,d,k⟩
  apply (p.stable u i j).relabel (restore_labels u e)
  · funext x
    rw [add_zero,Function.comp_apply,y,undo u]
  intro s g
  have t : a+s ∈ J := l.out u i ⟨le_add_of_nonneg_right g.1,by linarith [g.2]⟩
  exact ⟨by rw [← p.per]; exact C.periodic _ t,by rw [← e]; exact D.periodic _ t,r _ t⟩

theorem normal_motion (p : Evolution freeSpeed T F) : p.interior.HasElasticNormalVelocity := by
  intro t i x
  change inner ℝ (p.interior.velocity t x) (Flow.normal (F t) x) = -Flow.force (F t) x
  rw [p.velocity i,real_inner_smul_left,real_inner_self_eq_norm_sq,
    Flow.normal_unit (p.regular t (Ioo_subset_Icc_self i)),one_pow,mul_one]
  rfl

theorem stable_interval (p : Evolution freeSpeed T F) (u : a ∈ Ioo 0 T) (i : b ∈ Ioo 0 T)
    (j : a < b) : Stable (b-a) (shifted a F) :=
  free_stability (D:=p.interior) rfl ordConnected_Ioo (normal_motion p) u i j

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.free_stability
#print axioms MigrationGeometry.Carrier.Winding.normal_motion
#print axioms MigrationGeometry.Carrier.Winding.stable_interval
