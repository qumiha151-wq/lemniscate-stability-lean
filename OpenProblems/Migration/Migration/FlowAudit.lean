import Migration.FlowTurnEnds
import Migration.FlowTurnConverse
import Migration.FlowConservation

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`MigrationGeometry.Chart).isPrefixOf name then
      let dependencies ← collectAxioms name
      for ax in dependencies do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}."
      checked := checked + 1
  unless checked > 0 do
    throwError "No declarations found."
  logInfo m!"Audited {checked} moving-coordinate declarations with only standard axioms."

#print axioms MigrationGeometry.Chart.Slice.law
#print axioms MigrationGeometry.Chart.Graph.original
#print axioms MigrationGeometry.Chart.Graph.iff_system
#print axioms MigrationGeometry.Chart.Graph.mass_velocity
#print axioms MigrationGeometry.Chart.Graph.Jet.dynamics
#print axioms MigrationGeometry.Chart.Graph.Jet.turns
#print axioms MigrationGeometry.Chart.Data.iff_rate
#print axioms MigrationGeometry.Chart.Current.label
#print axioms MigrationGeometry.Chart.Label.circle
#print axioms MigrationGeometry.Chart.Graph.both
#print axioms MigrationGeometry.Chart.Graph.closed_phase
#print axioms MigrationGeometry.Chart.Turn.sign
#print axioms MigrationGeometry.Chart.Turn.profile_from_slice
#print axioms MigrationGeometry.Chart.Turn.Profile.affine
#print axioms MigrationGeometry.Chart.Turn.Profile.represent
#print axioms MigrationGeometry.Chart.Turn.Profile.solution
#print axioms MigrationGeometry.Chart.Turn.Code.realized
#print axioms MigrationGeometry.Chart.Turn.Profile.limits
#print axioms MigrationGeometry.Chart.Turn.Profile.coding
#print axioms MigrationGeometry.Chart.Turn.construct
