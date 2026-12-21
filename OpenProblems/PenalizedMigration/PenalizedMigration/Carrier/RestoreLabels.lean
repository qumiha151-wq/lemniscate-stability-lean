import PenalizedMigration.Carrier.ImageLabels

/-! # A comparison for original parametrizations even when the free flow is not in equal speed -/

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

theorem Stable.relabel {G : ℝ → ℝ → ℂ} (k : Stable T F) (d : Relabel q)
    (l : F 0 ∘ q = G 0)
    (b : ∀ t ∈ Icc 0 T, Function.Periodic (F t) period ∧
      Function.Periodic (G t) period ∧ range (F t) = range (G t)) :
    Stable T G := by
  intro ε i
  filter_upwards [k ε i] with γ w
  obtain ⟨X,p,e,h⟩ := w
  have m := d.physical p
  refine ⟨_,m,by rw [e,l],fun s j => ?_⟩
  obtain ⟨u,v,r⟩ := b s j
  have z := d.range (X s)
  exact ⟨near_of_range (h s j).1 (p.slices s j).1 v z.subset r.subset,
    near_of_range (h s j).2 u (m.slices s j).1 r.symm.subset z.symm.subset⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Stable.relabel
