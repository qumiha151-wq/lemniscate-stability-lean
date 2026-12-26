import Lake
open Lake DSL

package turn_center_flow

require migration_reduction from ".."
require length_growth_reduction from "../../LengthGrowth"

@[default_target]
lean_lib TurnCenterFlow where
  globs := #[.andSubmodules `TurnCenterFlow]
