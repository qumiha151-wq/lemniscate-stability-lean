import CentroidEscape.ShortSolution

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`CentroidEscape.Short).isPrefixOf name then
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "Axiom audit failed: {name} depends on {axiomName}"
      checked := checked + 1
  unless checked > 0 do throwError "No centroid declarations checked"
  logInfo m!"Short centroid proof audit passed: {checked} declarations; standard axioms only."

#print axioms CentroidEscape.Short.Digits.control
#print axioms CentroidEscape.Short.Row.range
#print axioms CentroidEscape.Short.Segment.error_bound
#print axioms CentroidEscape.Short.Chain.complete
#print axioms CentroidEscape.Short.Center.cover
#print axioms CentroidEscape.Short.Position.cover
#print axioms CentroidEscape.Short.Curvature.cover
#print axioms CentroidEscape.Short.Chord.inside
#print axioms CentroidEscape.Short.Chord.box
#print axioms CentroidEscape.Short.Chord.fixed
#print axioms CentroidEscape.Short.full_mid
#print axioms CentroidEscape.Short.matched
#print axioms CentroidEscape.Short.factor
#print axioms CentroidEscape.Short.smooth_FEF_centroid_escape
