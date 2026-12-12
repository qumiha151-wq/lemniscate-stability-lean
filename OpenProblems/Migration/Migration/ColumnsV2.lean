import Migration.FirstDigits

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def vChunks6 : List (List Raw) := [angleT6P0,angleT6P1,angleT6P2,angleT6P3,angleT6P4,angleT6P5,angleT6P6,angleT6P7,angleT6P8,angleT6P9,angleT6P10,angleT6P11,angleT6P12,angleT6P13,angleT6P14,angleT6P15,angleT6P16,angleT6P17,angleT6P18]

theorem columnV6 : testColumn 6 vMode vChunks6 (codeAt slopeCodes 6) := by
  decide +kernel

noncomputable def vChunks7 : List (List Raw) := [angleT7P0,angleT7P1,angleT7P2,angleT7P3,angleT7P4,angleT7P5,angleT7P6,angleT7P7,angleT7P8,angleT7P9,angleT7P10,angleT7P11,angleT7P12,angleT7P13]

theorem columnV7 : testColumn 7 vMode vChunks7 (codeAt slopeCodes 7) := by
  decide +kernel

noncomputable def vChunks8 : List (List Raw) := [angleT8P0,angleT8P1,angleT8P2,angleT8P3,angleT8P4,angleT8P5,angleT8P6,angleT8P7]

theorem columnV8 : testColumn 8 vMode vChunks8 (codeAt slopeCodes 8) := by
  decide +kernel

noncomputable def vChunks9 : List (List Raw) := [angleT9P0]

theorem columnV9 : testColumn 9 vMode vChunks9 (codeAt slopeCodes 9) := by
  decide +kernel

noncomputable def vChunks10 : List (List Raw) := [angleT10P0]

theorem columnV10 : testColumn 10 vMode vChunks10 (codeAt slopeCodes 10) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
