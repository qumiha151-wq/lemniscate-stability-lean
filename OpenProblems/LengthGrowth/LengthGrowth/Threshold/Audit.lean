import LengthGrowth.Threshold.Theorem
import Lean.Util.CollectAxioms

/-! Verify the project axiom set and the number of declarations checked
in this verification. -/

open Lean Elab Command in
run_cmd do
  let mut n : Nat := 0
  let mut q : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`LengthGrowth).isPrefixOf name || (`FreeElasticScalar).isPrefixOf name then
      for ax in (← collectAxioms name) do
        unless (#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      n := n + 1
      if (`LengthGrowth.Threshold).isPrefixOf name then q := q + 1
  unless q > 0 do throwError "Threshold lemmas not loaded"
  logInfo m!"Axiom audit passed for {n} declarations including {q} in the Threshold namespace."
