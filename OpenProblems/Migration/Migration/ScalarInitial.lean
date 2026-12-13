import Migration.ScalarInitialData

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open ExactInitial AngleRecovery.Parametric
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def exceptional (i : ℕ) : Bool := i == 0 || i == 1 || i == 24

private def baseExtras : List ExactInitial.Mode :=
  [(1,-9645444668095,-141139186001052),(24,-627752817810,-3036741013498)]

/-- Compare ordinary frequencies with the original triples after the
change of denominator. No coefficient comparison is an assumption. -/
theorem scalar_ordinary :
    (((scalarHigh ++ scalarLow).map asTrig).filter fun m => !(exceptional m.1)) =
      (referenceModes.filter fun m => !(exceptional m.1)).map (scaleRow (2^68)) := by
  decide +kernel

private theorem scalar_extra_checks :
    (((scalarHigh ++ scalarLow).map asTrig).filter fun m => exceptional m.1) = scalarExtras ∧
      (referenceModes.filter fun m => exceptional m.1) = baseExtras := by
  decide +kernel

/-- The zero mode and two corrected frequencies are an exact rational
identity, retaining the two corrections as distinct dyadic summands. -/
private theorem combine (x t : ℝ) :
    (series scalarExtras x + (((2:ℤ)^68 : ℤ) : ℝ) * t) / 2^114 =
      (110290786044583 + (series baseExtras x + t)) / 70368744177664 +
      (113680087014457274194441 / 40564819207303340847894502572032) * Real.sin x +
      (69782410448738776397108433 / 10384593717069655257060992658440192) * Real.cos (24*x) := by
  norm_num [series,scalarExtras,baseExtras]
  ring

theorem scalar_initial_raw (x : ℝ) :
    (oneSide scalarHigh x + oneSide scalarLow x) / 2^114 = initialAngle x := by
  rw [← oneSide_append,oneSide,initialAngle,raw,series_split exceptional
    ((scalarHigh ++ scalarLow).map asTrig) x,series_split exceptional referenceModes x,
    scalar_ordinary,scalar_extra_checks.1,scalar_extra_checks.2,series_scaleRow]
  exact combine x _

/-- The exact double-layer initial angle, rotated by pi as in the launch. -/
theorem scalar_initial : twoLayerPhase 114 scalarHigh scalarLow = rawInitial := by
  funext x
  rw [twoLayerPhase,scalar_initial_raw,rawInitial]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun

#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.scalar_ordinary
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.scalar_initial_raw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.scalar_initial
