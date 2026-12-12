import Migration.FirstDigits

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def vChunks1 : List (List Raw) := [angleT1P0,angleT1P1,angleT1P2,angleT1P3,angleT1P4,angleT1P5,angleT1P6,angleT1P7,angleT1P8,angleT1P9,angleT1P10,angleT1P11,angleT1P12,angleT1P13,angleT1P14,angleT1P15,angleT1P16,angleT1P17,angleT1P18,angleT1P19,angleT1P20,angleT1P21,angleT1P22,angleT1P23,angleT1P24,angleT1P25,angleT1P26,angleT1P27,angleT1P28]

theorem columnV1 : testColumn 1 vMode vChunks1 (codeAt slopeCodes 1) := by
  decide +kernel

noncomputable def vChunks2 : List (List Raw) := [angleT2P0,angleT2P1,angleT2P2,angleT2P3,angleT2P4,angleT2P5,angleT2P6,angleT2P7,angleT2P8,angleT2P9,angleT2P10,angleT2P11,angleT2P12,angleT2P13,angleT2P14,angleT2P15,angleT2P16,angleT2P17,angleT2P18,angleT2P19,angleT2P20,angleT2P21,angleT2P22,angleT2P23,angleT2P24,angleT2P25,angleT2P26,angleT2P27,angleT2P28]

theorem columnV2 : testColumn 2 vMode vChunks2 (codeAt slopeCodes 2) := by
  decide +kernel

noncomputable def vChunks3 : List (List Raw) := [angleT3P0,angleT3P1,angleT3P2,angleT3P3,angleT3P4,angleT3P5,angleT3P6,angleT3P7,angleT3P8,angleT3P9,angleT3P10,angleT3P11,angleT3P12,angleT3P13,angleT3P14,angleT3P15,angleT3P16,angleT3P17,angleT3P18,angleT3P19,angleT3P20,angleT3P21,angleT3P22,angleT3P23,angleT3P24,angleT3P25,angleT3P26,angleT3P27]

theorem columnV3 : testColumn 3 vMode vChunks3 (codeAt slopeCodes 3) := by
  decide +kernel

noncomputable def vChunks4 : List (List Raw) := [angleT4P0,angleT4P1,angleT4P2,angleT4P3,angleT4P4,angleT4P5,angleT4P6,angleT4P7,angleT4P8,angleT4P9,angleT4P10,angleT4P11,angleT4P12,angleT4P13,angleT4P14,angleT4P15,angleT4P16,angleT4P17,angleT4P18,angleT4P19,angleT4P20,angleT4P21,angleT4P22,angleT4P23,angleT4P24,angleT4P25,angleT4P26]

theorem columnV4 : testColumn 4 vMode vChunks4 (codeAt slopeCodes 4) := by
  decide +kernel

noncomputable def vChunks5 : List (List Raw) := [angleT5P0,angleT5P1,angleT5P2,angleT5P3,angleT5P4,angleT5P5,angleT5P6,angleT5P7,angleT5P8,angleT5P9,angleT5P10,angleT5P11,angleT5P12,angleT5P13,angleT5P14,angleT5P15,angleT5P16,angleT5P17,angleT5P18,angleT5P19,angleT5P20,angleT5P21,angleT5P22,angleT5P23,angleT5P24,angleT5P25,angleT5P26]

theorem columnV5 : testColumn 5 vMode vChunks5 (codeAt slopeCodes 5) := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
