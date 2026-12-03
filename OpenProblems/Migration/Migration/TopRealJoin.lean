import Migration.TopRealFit
import Migration.TopWordBlock

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def topRealBlock12_0 : NormBlock 192 12 :=
  ⟨topRealWords12_0, 83893679105823000, topRealWords12_0_fit, topRealWords12_0_norm⟩

def topRealBlock12_1 : NormBlock 192 12 :=
  ⟨topRealWords12_1, 732404540960063629150000, topRealWords12_1_fit, topRealWords12_1_norm⟩

def topRealBlock12_2 : NormBlock 192 12 :=
  ⟨topRealWords12_2, 836170154186365794395146200, topRealWords12_2_fit, topRealWords12_2_norm⟩

def topRealBlock12_3 : NormBlock 192 12 :=
  ⟨topRealWords12_3, 196080353276714364359650761160726160, topRealWords12_3_fit, topRealWords12_3_norm⟩

def topRealBlock12_4 : NormBlock 192 12 :=
  ⟨topRealWords12_4, 33159792726101943819417176412571960960, topRealWords12_4_fit, topRealWords12_4_norm⟩

def topRealBlock12_5 : NormBlock 192 12 :=
  ⟨topRealWords12_5, 5042670466831158862394018391101317573745707080, topRealWords12_5_fit, topRealWords12_5_norm⟩

def topRealBlock12_6 : NormBlock 192 12 :=
  ⟨topRealWords12_6, 209176872678828636887383639823491679282955270220, topRealWords12_6_fit, topRealWords12_6_norm⟩

def topRealBlock12_7 : NormBlock 192 12 :=
  ⟨topRealWords12_7, 495272670925040860357945837754792275888995011856, topRealWords12_7_fit, topRealWords12_7_norm⟩

def topRealBlock12_8 : NormBlock 192 12 :=
  ⟨topRealWords12_8, 410015024952043182356533800597847120816243122700, topRealWords12_8_fit, topRealWords12_8_norm⟩

def topRealBlock12_9 : NormBlock 192 12 :=
  ⟨topRealWords12_9, 8795794125569637919996398740603293759075762710, topRealWords12_9_fit, topRealWords12_9_norm⟩

def topRealBlock12_10 : NormBlock 192 12 :=
  ⟨topRealWords12_10, 12385788850507136360360694101146528202530, topRealWords12_10_fit, topRealWords12_10_norm⟩

def topRealBlock12_11 : NormBlock 192 12 :=
  ⟨topRealWords12_11, 5853291035714469611606910996000823320, topRealWords12_11_fit, topRealWords12_11_norm⟩

def topRealBlock12_12 : NormBlock 192 12 :=
  ⟨topRealWords12_12, 313920074010669866999844792850, topRealWords12_12_fit, topRealWords12_12_norm⟩

def topRealBlock12_13 : NormBlock 192 12 :=
  ⟨topRealWords12_13, 61602378565277754391775950, topRealWords12_13_fit, topRealWords12_13_norm⟩

def topRealBlock12_14 : NormBlock 192 12 :=
  ⟨topRealWords12_14, 775779901023541800, topRealWords12_14_fit, topRealWords12_14_norm⟩

def topRealBlock12_15 : NormBlock 192 12 :=
  ⟨topRealWords12_15, 1180795418923200, topRealWords12_15_fit, topRealWords12_15_norm⟩

def topRealBlock13_0 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_0 topRealBlock12_1

def topRealBlock13_1 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_2 topRealBlock12_3

def topRealBlock13_2 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_4 topRealBlock12_5

def topRealBlock13_3 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_6 topRealBlock12_7

def topRealBlock13_4 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_8 topRealBlock12_9

def topRealBlock13_5 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_10 topRealBlock12_11

def topRealBlock13_6 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_12 topRealBlock12_13

def topRealBlock13_7 : NormBlock 192 13 :=
  NormBlock.join topRealBlock12_14 topRealBlock12_15

def topRealBlock14_0 : NormBlock 192 14 :=
  NormBlock.join topRealBlock13_0 topRealBlock13_1

def topRealBlock14_1 : NormBlock 192 14 :=
  NormBlock.join topRealBlock13_2 topRealBlock13_3

def topRealBlock14_2 : NormBlock 192 14 :=
  NormBlock.join topRealBlock13_4 topRealBlock13_5

def topRealBlock14_3 : NormBlock 192 14 :=
  NormBlock.join topRealBlock13_6 topRealBlock13_7

def topRealBlock15_0 : NormBlock 192 15 :=
  NormBlock.join topRealBlock14_0 topRealBlock14_1

def topRealBlock15_1 : NormBlock 192 15 :=
  NormBlock.join topRealBlock14_2 topRealBlock14_3

def topRealBlock16_0 : NormBlock 192 16 :=
  NormBlock.join topRealBlock15_0 topRealBlock15_1

abbrev topRealWords16_0 := topRealBlock16_0.words

theorem topRealWords16_0_total : topRealBlock16_0.total = 1128303045573311491321301762412736851625085740536 := by decide +kernel

theorem topRealWords16_0_norm : readNorm 192 16 topRealWords16_0 = 1128303045573311491321301762412736851625085740536 :=
  topRealBlock16_0.correct.trans topRealWords16_0_total

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
