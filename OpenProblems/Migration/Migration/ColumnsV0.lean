import Migration.FirstDigits

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def vChunks0 : List (List Raw) := [angleT0P0,angleT0P1,angleT0P2,angleT0P3,angleT0P4,angleT0P5,angleT0P6,angleT0P7,angleT0P8,angleT0P9,angleT0P10,angleT0P11,angleT0P12,angleT0P13,angleT0P14,angleT0P15,angleT0P16,angleT0P17,angleT0P18,angleT0P19,angleT0P20,angleT0P21,angleT0P22,angleT0P23,angleT0P24,angleT0P25,angleT0P26,angleT0P27,angleT0P28]

theorem columnV0 : testColumn 0 vMode vChunks0 (codeAt slopeCodes 0) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
