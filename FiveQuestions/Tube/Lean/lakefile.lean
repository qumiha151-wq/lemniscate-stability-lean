import Lake
open Lake DSL

package support_tube
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib NoSubharmonics

@[default_target]
lean_lib Elliptic

@[default_target]
lean_lib Pendulum
