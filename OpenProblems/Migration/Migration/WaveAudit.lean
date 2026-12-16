import Migration.WaveFinal

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`MigrationGeometry.Wave).isPrefixOf name then
      let dependencies ← collectAxioms name
      for ax in dependencies do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}."
      checked := checked + 1
  unless checked > 0 do
    throwError "No declarations found."
  logInfo m!"Audited {checked} phase declarations with only standard axioms."

#print axioms MigrationGeometry.Wave.Sheet.dissipation
#print axioms MigrationGeometry.Wave.Sheet.no_collapse
#print axioms MigrationGeometry.Wave.Sheet.lift_exact
#print axioms MigrationGeometry.Wave.Lift.reverse_heat
#print axioms MigrationGeometry.Wave.Lift.stability
#print axioms MigrationGeometry.Wave.Lift.recover
#print axioms MigrationGeometry.Wave.Lift.unchanged
#print axioms MigrationGeometry.Wave.Sheet.strict
#print axioms MigrationGeometry.Wave.Sheet.equality_case
#print axioms MigrationGeometry.Wave.Plane.Base.from_axes
#print axioms MigrationGeometry.Wave.Plane.Base.steady
#print axioms MigrationGeometry.Wave.Plane.Base.level
#print axioms MigrationGeometry.Wave.Plane.Variation.linear
#print axioms MigrationGeometry.Wave.Plane.Response.closed_system
#print axioms MigrationGeometry.Wave.Plane.all_neutral
#print axioms MigrationGeometry.Wave.Plane.Base.neutral_injective
#print axioms MigrationGeometry.Wave.Plane.Inverse.all
#print axioms MigrationGeometry.Wave.Plane.Inverse.unique_parameters
#print axioms MigrationGeometry.Wave.Sheet.projected
#print axioms MigrationGeometry.Wave.Sheet.annihilate
#print axioms MigrationGeometry.Wave.Plane.Inverse.iff_periodic
#print axioms MigrationGeometry.Wave.Plane.Inverse.first_moments
#print axioms MigrationGeometry.Wave.Plane.Inverse.solution_unique
#print axioms MigrationGeometry.Wave.Plane.Base.thin_aligned
#print axioms MigrationGeometry.Wave.Plane.Inverse.uniform
#print axioms MigrationGeometry.Wave.Plane.Inverse.controlled_inverse
#print axioms MigrationGeometry.Wave.Plane.Tip.on_thin
#print axioms MigrationGeometry.Wave.Plane.Tip.reflection
#print axioms MigrationGeometry.Wave.Plane.Tip.forced
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.canonical
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.bound_N
#print axioms MigrationGeometry.Wave.Plane.Tip.lower
#print axioms MigrationGeometry.Wave.Plane.Tip.upper
#print axioms MigrationGeometry.Wave.Plane.Tip.sharp
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.data
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.evaluate
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.vertical
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.horizontal
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.gauge
#print axioms MigrationGeometry.Wave.Plane.Tip.split
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.decomposition
