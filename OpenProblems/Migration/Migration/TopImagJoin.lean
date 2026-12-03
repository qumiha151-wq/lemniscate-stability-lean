import Migration.TopImagFit
import Migration.TopWordBlock

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def topImagBlock12_0 : NormBlock 192 12 :=
  ⟨topImagWords12_0, 87678975770295400, topImagWords12_0_fit, topImagWords12_0_norm⟩

def topImagBlock12_1 : NormBlock 192 12 :=
  ⟨topImagWords12_1, 709672633344428571384000, topImagWords12_1_fit, topImagWords12_1_norm⟩

def topImagBlock12_2 : NormBlock 192 12 :=
  ⟨topImagWords12_2, 823426090240948164319000800, topImagWords12_2_fit, topImagWords12_2_norm⟩

def topImagBlock12_3 : NormBlock 192 12 :=
  ⟨topImagWords12_3, 196189722509359407119839892918721800, topImagWords12_3_fit, topImagWords12_3_norm⟩

def topImagBlock12_4 : NormBlock 192 12 :=
  ⟨topImagWords12_4, 32415469135736600070476203580831070720, topImagWords12_4_fit, topImagWords12_4_norm⟩

def topImagBlock12_5 : NormBlock 192 12 :=
  ⟨topImagWords12_5, 4464534098051120153115303169895861213281953840, topImagWords12_5_fit, topImagWords12_5_norm⟩

def topImagBlock12_6 : NormBlock 192 12 :=
  ⟨topImagWords12_6, 202537416476041312561262963421778194488769721720, topImagWords12_6_fit, topImagWords12_6_norm⟩

def topImagBlock12_7 : NormBlock 192 12 :=
  ⟨topImagWords12_7, 380043183832730904357843723206392261847416730920, topImagWords12_7_fit, topImagWords12_7_norm⟩

def topImagBlock12_8 : NormBlock 192 12 :=
  ⟨topImagWords12_8, 396684339315436720686579072621097281881771928680, topImagWords12_8_fit, topImagWords12_8_norm⟩

def topImagBlock12_9 : NormBlock 192 12 :=
  ⟨topImagWords12_9, 8674966488457916076601814275314252940784094400, topImagWords12_9_fit, topImagWords12_9_norm⟩

def topImagBlock12_10 : NormBlock 192 12 :=
  ⟨topImagWords12_10, 12069727280496886903617828324185056222360, topImagWords12_10_fit, topImagWords12_10_norm⟩

def topImagBlock12_11 : NormBlock 192 12 :=
  ⟨topImagWords12_11, 5802988173064896126630674999429853200, topImagWords12_11_fit, topImagWords12_11_norm⟩

def topImagBlock12_12 : NormBlock 192 12 :=
  ⟨topImagWords12_12, 315326432348378218787170698800, topImagWords12_12_fit, topImagWords12_12_norm⟩

def topImagBlock12_13 : NormBlock 192 12 :=
  ⟨topImagWords12_13, 57874072404466996930580600, topImagWords12_13_fit, topImagWords12_13_norm⟩

def topImagBlock12_14 : NormBlock 192 12 :=
  ⟨topImagWords12_14, 784178691195187800, topImagWords12_14_fit, topImagWords12_14_norm⟩

def topImagBlock12_15 : NormBlock 192 12 :=
  ⟨topImagWords12_15, 1260489064310800, topImagWords12_15_fit, topImagWords12_15_norm⟩

def topImagBlock13_0 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_0 topImagBlock12_1

def topImagBlock13_1 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_2 topImagBlock12_3

def topImagBlock13_2 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_4 topImagBlock12_5

def topImagBlock13_3 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_6 topImagBlock12_7

def topImagBlock13_4 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_8 topImagBlock12_9

def topImagBlock13_5 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_10 topImagBlock12_11

def topImagBlock13_6 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_12 topImagBlock12_13

def topImagBlock13_7 : NormBlock 192 13 :=
  NormBlock.join topImagBlock12_14 topImagBlock12_15

def topImagBlock14_0 : NormBlock 192 14 :=
  NormBlock.join topImagBlock13_0 topImagBlock13_1

def topImagBlock14_1 : NormBlock 192 14 :=
  NormBlock.join topImagBlock13_2 topImagBlock13_3

def topImagBlock14_2 : NormBlock 192 14 :=
  NormBlock.join topImagBlock13_4 topImagBlock13_5

def topImagBlock14_3 : NormBlock 192 14 :=
  NormBlock.join topImagBlock13_6 topImagBlock13_7

def topImagBlock15_0 : NormBlock 192 15 :=
  NormBlock.join topImagBlock14_0 topImagBlock14_1

def topImagBlock15_1 : NormBlock 192 15 :=
  NormBlock.join topImagBlock14_2 topImagBlock14_3

def topImagBlock16_0 : NormBlock 192 16 :=
  NormBlock.join topImagBlock15_0 topImagBlock15_1

abbrev topImagWords16_0 := topImagBlock16_0.words

theorem topImagWords16_0_total : topImagBlock16_0.total = 992404452318859901679809078101062991563281755840 := by decide +kernel

theorem topImagWords16_0_norm : readNorm 192 16 topImagWords16_0 = 992404452318859901679809078101062991563281755840 :=
  topImagBlock16_0.correct.trans topImagWords16_0_total

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
