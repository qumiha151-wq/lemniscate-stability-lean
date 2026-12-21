import PenalizedMigration.Carrier.LabelTransport

/-! # Preservation of two-sided image comparisons under changes of labels -/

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

theorem near_range {X Y : ℝ → ℂ} (d : Function.Periodic Y period)
    (e : range X ⊆ range Y) : Near X Y 0 := by
  intro x _
  obtain ⟨y,g⟩ := e (mem_range_self x)
  obtain ⟨z,i,l⟩ := d.exists_mem_Ico PhysicalModes.period_pos y 0
  rw [zero_add] at i
  exact ⟨z,Ico_subset_Icc_self i,by rw [← l,g,dist_self]⟩

theorem near_of_range {X Y U V : ℝ → ℂ} {ε : ℝ} (n : Near X Y ε)
    (d : Function.Periodic X period) (e : Function.Periodic V period)
    (l : range U ⊆ range X) (k : range Y ⊆ range V) : Near U V ε := by
  simpa only [zero_add,add_zero] using ((near_range d l).trans n).trans (near_range e k)

theorem Relabel.range (d : Relabel q) (X : ℝ → ℂ) : Set.range (X ∘ q) = Set.range X := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact mem_range_self _
  rintro ⟨y,rfl⟩
  obtain ⟨z,j⟩ := d.onto y
  exact ⟨z,by rw [Function.comp_apply,j]⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.near_of_range
#print axioms MigrationGeometry.Carrier.Winding.Relabel.range
