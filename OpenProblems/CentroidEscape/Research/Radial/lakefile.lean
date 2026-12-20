import Lake
open Lake DSL

package radial_centroid

require soliton_classification from "../../../SolitonClassification"
require centroid_escape from "../.."

@[default_target]
lean_lib RadialCentroid where
  globs := #[.andSubmodules `RadialCentroid]
