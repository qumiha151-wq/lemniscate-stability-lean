import PenalizedMigration.Carrier.WindingInverse

/-! # Spatial translation and preservation of real initial data for fixed winding -/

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
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

theorem Solution.shifted (p : Solution hh m d z) (a : ℝ) : Solution hh m (shiftLaunch a d) (shift a z) := by
  apply of_fixed
  · change heat h (shiftData a d.1) + _ = shiftSpectrum a z.1
    rw [←(law h m).1.translate,←shift_lift,←shift_heat,←shift_add,p.fixed.1]
  · change heat h (shiftData a d.2) + _ = shiftSpectrum a z.2
    rw [←(law h m).2.translate,←shift_lift,←shift_heat,←shift_add,p.fixed.2]

theorem Solution.reflected (p : Solution hh m d z) : Solution hh m (reflectLaunch d) (conjugate z) := by
  apply of_fixed
  · change heat h (reflectData d.1) + _ = reflect z.1
    rw [←(law h m).1.real,←reflect_lift,←reflect_heat,←reflect_add,p.fixed.1]
  · change heat h (reflectData d.2) + _ = reflect z.2
    rw [←(law h m).2.real,←reflect_lift,←reflect_heat,←reflect_add,p.fixed.2]

theorem Solution.real (p : Solution hh m d z) (sym : reflectLaunch d = d) : conjugate z = z :=
  (sym ▸ p.reflected : Solution hh m d (conjugate z)).unique p

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Solution.shifted
#print axioms MigrationGeometry.Carrier.Winding.Solution.real
