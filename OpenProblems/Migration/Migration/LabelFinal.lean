import Migration.LabelConclusion
import Migration.LabelPath
import Migration.LabelRate
import Migration.LabelLoad
import Migration.LabelGrid
import Migration.LabelLimit

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


open Panel

def capIndex (i : ℕ) : Fin 454 := ⟨453-i,by omega⟩
def referenceRoot (i : ℕ) := LabelRate.root (453-i)

/-- Inputs still required for the concrete path. The numerical prefix and
source comparisons, the change of labels and all joins are derived below. -/
structure PanelInputs (P : ℕ → Panel) : Prop where
  zero : (P 0).t 0 = 0
  joins : ∀ i < 453, (P i).Joins (P (i+1))
  clock : ∀ i < 454, (P i).Clock
  width_eq : ∀ i < 454, (P i).S = LabelRate.h (453-i)
  shape : ∀ i < 454, (P i).Enclosed (capIndex i)
  source : ∀ i < 454, (P i).integralMass ≤ PhysicalModes.period * Panel.load (453-i)^2
  tube : ∀ i < 454, Panel.Tube P referenceRoot i
  radius : (P 0).ρ 0 ≤ LabelTable.lastHigh * LabelTable.guard
  nodes : ∀ i : Fin 2048, ((P 0).Y 0 (PhysicalModes.period * (i.val:ℝ)/2048)).im ≤ -(71/10000)
  scale : (P 453).ρ (P 453).S = 8
  anchor : (P 453).b (P 453).S = curve 0
  raw : (P 453).f (P 453).S = rawInitial

theorem PanelInputs.step {P : ℕ → Panel} (p : PanelInputs P) {j : ℕ} (hj : j < 454) :
    Segment ((P j).seen 0) ((P j).seen (P j).S) (Panel.cost j) := by
  have hg := Panel.growth P referenceRoot (j:=j) p.zero
    (fun i hi => p.clock i (hi.trans_lt hj)) (fun i hi => p.joins i (by omega)) (p.tube j hj)
  refine (P j).rms_load (p.shape j hj).bend hj hg ?_ (p.source j hj)
  apply le_trans _ (LabelRate.prefix hj)
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have le := Finset.mem_range.mp hi
  unfold Panel.bill referenceRoot
  rw [p.width_eq i (by omega)]

theorem migration_of_reference {P : ℕ → Panel} (p : PanelInputs P) :
    StrictMigration ((P 453).t (P 453).S) := by
  have sc := p.radius.trans LabelTable.last_bound
  exact migration_of_panels (n:=453) P (d:=Panel.cost) (fun _ hi => p.step (by omega))
    p.joins p.zero sc ((P 0).top_grid sc (p.shape 0 (by decide)).last_slope_bound p.nodes) Panel.total_cost p.scale p.anchor p.raw

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.PanelInputs.step
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.migration_of_reference
