import Lake
open Lake DSL

package ellipse_windows
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib Disks

@[default_target]
lean_lib Axis

@[default_target]
lean_lib Star

@[default_target]
lean_lib LocalEllipse

@[default_target]
lean_lib DiameterLaw
