import Lake
open Lake DSL

package phase_hull_flow

require migration_reduction from ".."
require length_growth_reduction from "../../LengthGrowth"

@[default_target]
lean_lib PhaseHullFlow where
  globs := #[.andSubmodules `PhaseHullFlow]
