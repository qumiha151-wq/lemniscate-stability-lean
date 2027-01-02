import Lake
open Lake DSL

package reflected_edge
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib ReflectedEdge

@[default_target]
lean_lib CubicPassage

@[default_target]
lean_lib TailTransport

@[default_target]
lean_lib ResonanceBound

@[default_target]
lean_lib DiskLabels

@[default_target]
lean_lib CircleEdge

@[default_target]
lean_lib FiveLabels

@[default_target]
lean_lib Quadratic

@[default_target]
lean_lib Shifted

@[default_target]
lean_lib Multiplicity

@[default_target]
lean_lib PositiveModes

@[default_target]
lean_lib Offset

@[default_target]
lean_lib Scale
