import Lake
open Lake DSL

package penalized_migration

require length_growth_reduction from "../LengthGrowth"
require migration_reduction from "../Migration"

@[default_target]
lean_lib PenalizedMigration where
  globs := #[.andSubmodules `PenalizedMigration]
