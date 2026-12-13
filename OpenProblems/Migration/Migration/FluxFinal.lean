import Migration.FluxCertificate
import Migration.InitialMeanFinal


noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


open AngularPiece


open LocalRate

namespace Archive

/-- Finite tests for the physical normal forcing, with no trigonometric
approximation of a moving direction among their hypotheses. -/
structure Funding (a : Archive) (b : ℕ → Account) : Prop where
  linked : Linked b
  rows : ∀ j ≤ 453,
    Estimates (LabelRate.h (453-j)) (a.encoded j) (b j) ∧
    Fits (b j) (LabelRate.h (453-j)) j

variable {a : Archive} {b : ℕ → Account}

theorem Funding.sources (f : a.Funding b) (c : a.Checks) (small : a.Small) :
    ∀ j ≤ 453, (a.pieces small j).Source j := by
  apply f.linked.sources (c.all small) (a.seams small)
  · rw [centreDir_initial (a.raw small),norm_neg]
    exact discarded_le_1296e36.trans (by norm_num)
  intro j hj
  obtain ⟨e,t⟩ := f.rows j hj
  rw [← a.widths small j hj] at e t
  refine ⟨e.inputs ?_,t⟩
  intro s x
  rw [a.angles small j hj,a.widths small j hj]
  exact a.encoded_eq hj s x

/-- The angle archive, the scalar tests and the source tests have
only coefficient conditions. The comparison along the restarted
smooth flows is still required. -/
theorem Funding.strict (f : a.Funding b) (c : a.Checks) (cover : a.Covered)
    (growth : ∀ j ≤ 453, Panel.Tube (a.P cover.small) referenceRoot j) :
    StrictMigration ((a.P cover.small 453).t (a.P cover.small 453).S) :=
  c.strict cover (f.sources c cover.small) growth

end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.sources
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.strict
