import PenalizedMigration.EnergyGlobal
import Lean.Util.CollectAxioms

#print axioms PenalizedMigration.AngleEnergy.Path.persistence
#print axioms PenalizedMigration.AngleEnergy.transfer

#print axioms PenalizedMigration.AngleEnergy.dissipation
#print axioms PenalizedMigration.AngleEnergy.clock_reaches
#print axioms PenalizedMigration.AngleEnergy.physical_transfer

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`PenalizedMigration.AngleEnergy).isPrefixOf name then
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "Axiom audit failed: {name} depends on {axiomName}"
      checked := checked + 1
  unless checked > 0 do throwError "No angle energy declarations checked"
  logInfo m!"Angle energy audit passed: {checked} declarations; standard axioms only."
