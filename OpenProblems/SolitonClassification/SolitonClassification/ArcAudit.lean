import SolitonClassification.ArcConclusion
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`ClosedSimilarity.ShapeMoments.Shooting).isPrefixOf name then
      let dependencies ← collectAxioms name
      for ax in dependencies do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}."
      checked := checked + 1
  unless checked > 0 do
    throwError "No declarations found."
  logInfo m!"Audited {checked} Shooting declarations with only standard axioms."

#print axioms ClosedSimilarity.ShapeMoments.Shooting.evolution
#print axioms ClosedSimilarity.ShapeMoments.Shooting.flow_rate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.sole
#print axioms ClosedSimilarity.ShapeMoments.Shooting.residual_analytic
#print axioms ClosedSimilarity.ShapeMoments.Shooting.periodic_iff
#print axioms ClosedSimilarity.ShapeMoments.Shooting.count
#print axioms ClosedSimilarity.ShapeMoments.Shooting.classification
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_domain
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_shapes
#print axioms ClosedSimilarity.ShapeMoments.Shooting.produces
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_recurring
#print axioms ClosedSimilarity.ShapeMoments.Shooting.shortest
#print axioms ClosedSimilarity.ShapeMoments.Shooting.unique_cover
#print axioms ClosedSimilarity.ShapeMoments.Shooting.four_numbers
#print axioms ClosedSimilarity.ShapeMoments.Shooting.infinite_overlap
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_crossings
#print axioms ClosedSimilarity.ShapeMoments.Shooting.primitive_record
#print axioms ClosedSimilarity.ShapeMoments.Shooting.all_images
#print axioms ClosedSimilarity.ShapeMoments.Shooting.images_classified
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_image_rule
#print axioms ClosedSimilarity.ShapeMoments.Shooting.finite_comparison
#print axioms ClosedSimilarity.ShapeMoments.Shooting.image_domain_test
#print axioms ClosedSimilarity.ShapeMoments.Shooting.subset_realized
#print axioms ClosedSimilarity.ShapeMoments.Shooting.from_image_alone
