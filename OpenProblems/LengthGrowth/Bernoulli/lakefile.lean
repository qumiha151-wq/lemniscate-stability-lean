import Lake
open Lake DSL

package bernoulli_flow

require length_growth_reduction from ".."
require soliton_classification from "../../SolitonClassification"

require one_turn_flow from "../OneTurn"

@[default_target]
lean_lib BernoulliFlow where
  globs := #[.andSubmodules `BernoulliFlow]
