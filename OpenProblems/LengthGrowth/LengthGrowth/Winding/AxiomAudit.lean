import LengthGrowth.Winding.Theorem
import LengthGrowth.Barrier.FlowAudit
import Lean.Util.CollectAxioms

/-! Check the standalone geometric estimates and their use in the
zero-turning solution of the free elastic flow. -/

#print axioms LengthGrowth.Winding.winding_flow
#print axioms LengthGrowth.Winding.Arc.cone
#print axioms LengthGrowth.Winding.Family.signal
#print axioms LengthGrowth.Winding.Family.oscillation
#print axioms LengthGrowth.Winding.Family.distribution
#print axioms LengthGrowth.Winding.Approximation.expansion
#print axioms LengthGrowth.Winding.excursion
#print axioms LengthGrowth.Winding.finite_outer

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut geometry : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`FreeElasticScalar).isPrefixOf name || (`LengthGrowth).isPrefixOf name then
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Axiom audit failed for {name} on {ax}"
      if (`LengthGrowth.Winding).isPrefixOf name then
        geometry := geometry + 1
      checked := checked + 1
  unless geometry > 0 do
    throwError "No geometric declarations were checked"
  logInfo m!"Winding audit passed for {geometry} geometric declarations and {checked} declarations in total using only standard axioms."
