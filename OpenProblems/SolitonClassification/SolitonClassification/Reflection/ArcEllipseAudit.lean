import SolitonClassification.Reflection.PhysicalEllipse
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let mut n : Nat := 0
  let mut t : Nat := 0
  for (name, ci) in (← getEnv).constants do
    if (`ClosedSimilarity.Limits.Selected.Family.Reflection.Timing).isPrefixOf name then
      for ax in (← collectAxioms name) do
        unless (#[`propext, `Classical.choice, `Quot.sound] : Array Name).contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      n := n + 1
      if ci.isTheorem then t := t + 1
  unless t > 0 do throwError "No project theorem imported"
  logInfo m!"Checked {n} declarations including {t} theorems in ClosedSimilarity.Limits.Selected.Family.Reflection.Timing."
