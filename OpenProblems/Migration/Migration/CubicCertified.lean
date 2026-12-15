import Migration.CubicTransfer
import Migration.CubicData

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive.Book
open LabelRate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def accounts (i : ℕ) := toAccount (values i) (values (i+1))
def fees (i : ℕ) := one (values i)
def sums (i : ℕ) := total (values i)

theorem tests {i : ℕ} (hi : i ≤ 453) :
    meshTest (item i) (Twin.row i).E = true ∧
    weightTest (item i) (Twin.row i).E (values i) (values (i+1)) = true ∧
    costTest (item i) (Twin.row i).E (values i) = true ∧
    stepTest (item i) (values i) (values (i+1)) = true := by
  simpa only [valid,Bool.and_eq_true,and_assoc] using item_valid i hi

theorem limits : MeshLimits := fun _ hi => mesh_correct (tests hi).1

theorem linked : Linked accounts := by
  constructor
  · change 8*31/10^34 ≤ ((values 454).o:ℝ)/unitDen
    rw [terminal,div_le_div_iff₀ (by norm_num) unit_pos]
    exact_mod_cast constants.2.2.2.2.1
  · intro i hi
    exact (weight_correct (tests (show i+1 ≤ 453 from hi)).2.1).2.2.1

theorem sheet : Sheet accounts fees sums := by
  refine ⟨linked,fun _ hi => (weight_correct (tests hi).2.1).1,
    fun _ hi => (weight_correct (tests hi).2.1).2.1,?_,
    fun _ hi => (weight_correct (tests hi).2.1).2.2.2.2,
    fun _ hi => fee_correct (tests hi).2.1 (tests hi).2.2.1,?_,
    fun _ hi => (step_correct (tests hi).2.2.2).1,
    fun _ hi => (step_correct (tests hi).2.2.2).2⟩
  · intro i hi
    obtain ⟨_,_,a,b,_⟩ := weight_correct (tests hi).2.1
    exact a.trans b
  · rw [sums,terminal,total,constants.2.2.2.2.2,Nat.cast_zero,zero_div]

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.limits
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.linked
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.sheet
