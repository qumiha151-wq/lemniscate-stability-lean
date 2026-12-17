import LengthGrowth.ActualFlow.SmoothOutcome
import LengthGrowth.Barrier.AxiomAudit
import Lean.Util.CollectAxioms

/-! Inspect the full route from the polynomial input to the purely
normal smooth closed flow, including both project namespaces. -/

#print axioms LengthGrowth.Barrier.exists_front
#print axioms LengthGrowth.RotatingFront.exists_stationary_front
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_growth_exists

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`FreeElasticScalar).isPrefixOf name || (`LengthGrowth).isPrefixOf name then
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Axiom audit failed: {name} depends on {ax}"
      checked := checked + 1
  unless checked > 0 do
    throwError "No project declarations were checked"
  logInfo m!"Closed flow audit passed for {checked} declarations using only standard axioms."
