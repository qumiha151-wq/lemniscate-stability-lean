import Lake
open Lake DSL

package one_turn_flow

require length_growth_reduction from ".."
require soliton_classification from "../../SolitonClassification"

@[default_target]
lean_lib OneTurnFlow where
  globs := #[.andSubmodules `OneTurnFlow]
