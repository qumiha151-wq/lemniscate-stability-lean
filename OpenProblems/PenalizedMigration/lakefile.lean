import Lake
open Lake DSL

package penalized_migration

require length_growth_reduction from "../LengthGrowth"

@[default_target]
lean_lib PenalizedMigration where
  globs := #[.andSubmodules `PenalizedMigration]
