import Lake
open Lake DSL

package circular_returns
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib ReturnDip

@[default_target]
lean_lib PulseShift

@[default_target]
lean_lib CircularGap

@[default_target]
lean_lib GapPhase

@[default_target]
lean_lib OrderRank

@[default_target]
lean_lib CubicTransfer

@[default_target]
lean_lib GapCuts

@[default_target]
lean_lib DetunedRank

@[default_target]
lean_lib FiveReturn

@[default_target]
lean_lib MomentCounts

@[default_target]
lean_lib ShotMatch

@[default_target]
lean_lib RotationBound

@[default_target]
lean_lib SwitchMatch

@[default_target]
lean_lib Twist

@[default_target]
lean_lib Polar

@[default_target]
lean_lib LogGap

@[default_target]
lean_lib Harmonic
