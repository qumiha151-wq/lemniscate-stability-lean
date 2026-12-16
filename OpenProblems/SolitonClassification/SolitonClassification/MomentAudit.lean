import SolitonClassification.MomentAnswer
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`ClosedSimilarity.ShapeMoments).isPrefixOf name then
      let dependencies ← collectAxioms name
      for ax in dependencies do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}."
      checked := checked + 1
  unless checked > 0 do
    throwError "No declarations found."
  logInfo m!"Audited {checked} ShapeMoments declarations with only standard axioms."

#print axioms ClosedSimilarity.ShapeMoments.Images.three_criteria
#print axioms ClosedSimilarity.ShapeMoments.Images.five_numbers
#print axioms ClosedSimilarity.ShapeMoments.Images.all_recurring
#print axioms ClosedSimilarity.ShapeMoments.Images.uniform_reconstruction
#print axioms ClosedSimilarity.ShapeMoments.all_lengths
