import Migration.SecondGather
import Migration.ThirdReady
import Migration.RateGather
import Migration.ColumnsF0
import Migration.ColumnsF1
import Migration.ColumnsA0
import Migration.ColumnsA1
import Migration.ColumnsR0
import Migration.ColumnsR1
import Migration.ColumnsQ0
import Migration.ColumnsQ1

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords (wordRow listQ listR checkedR)
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

private theorem align8 (p0 p1 p2 p3 p4 p5 p6 p7 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem align14 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem align19 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem align27 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 ++ p21 ++ p22 ++ p23 ++ p24 ++ p25 ++ p26 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem align28 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 ++ p21 ++ p22 ++ p23 ++ p24 ++ p25 ++ p26 ++ p27 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem align29 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : List Raw) :
    p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 ++ p21 ++ p22 ++ p23 ++ p24 ++ p25 ++ p26 ++ p27 ++ p28 ++ [] = [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28].flatten := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_assoc]

private theorem rowF0 : AtTime fMode 0 angleT0 (codeAt fCodes 0) := by
  have e : angleT0=vChunks0.flatten :=
    align29 angleT0P0 angleT0P1 angleT0P2 angleT0P3 angleT0P4 angleT0P5 angleT0P6 angleT0P7 angleT0P8 angleT0P9 angleT0P10 angleT0P11 angleT0P12 angleT0P13 angleT0P14 angleT0P15 angleT0P16 angleT0P17 angleT0P18 angleT0P19 angleT0P20 angleT0P21 angleT0P22 angleT0P23 angleT0P24 angleT0P25 angleT0P26 angleT0P27 angleT0P28
  rewrite [e]
  exact columnF0.pack_eq

private theorem rowF1 : AtTime fMode 1 angleT1 (codeAt fCodes 1) := by
  have e : angleT1=vChunks1.flatten :=
    align29 angleT1P0 angleT1P1 angleT1P2 angleT1P3 angleT1P4 angleT1P5 angleT1P6 angleT1P7 angleT1P8 angleT1P9 angleT1P10 angleT1P11 angleT1P12 angleT1P13 angleT1P14 angleT1P15 angleT1P16 angleT1P17 angleT1P18 angleT1P19 angleT1P20 angleT1P21 angleT1P22 angleT1P23 angleT1P24 angleT1P25 angleT1P26 angleT1P27 angleT1P28
  rewrite [e]
  exact columnF1.pack_eq

private theorem rowF2 : AtTime fMode 2 angleT2 (codeAt fCodes 2) := by
  have e : angleT2=vChunks2.flatten :=
    align29 angleT2P0 angleT2P1 angleT2P2 angleT2P3 angleT2P4 angleT2P5 angleT2P6 angleT2P7 angleT2P8 angleT2P9 angleT2P10 angleT2P11 angleT2P12 angleT2P13 angleT2P14 angleT2P15 angleT2P16 angleT2P17 angleT2P18 angleT2P19 angleT2P20 angleT2P21 angleT2P22 angleT2P23 angleT2P24 angleT2P25 angleT2P26 angleT2P27 angleT2P28
  rewrite [e]
  exact columnF2.pack_eq

private theorem rowF3 : AtTime fMode 3 angleT3 (codeAt fCodes 3) := by
  have e : angleT3=vChunks3.flatten :=
    align28 angleT3P0 angleT3P1 angleT3P2 angleT3P3 angleT3P4 angleT3P5 angleT3P6 angleT3P7 angleT3P8 angleT3P9 angleT3P10 angleT3P11 angleT3P12 angleT3P13 angleT3P14 angleT3P15 angleT3P16 angleT3P17 angleT3P18 angleT3P19 angleT3P20 angleT3P21 angleT3P22 angleT3P23 angleT3P24 angleT3P25 angleT3P26 angleT3P27
  rewrite [e]
  exact columnF3.pack_eq

private theorem rowF4 : AtTime fMode 4 angleT4 (codeAt fCodes 4) := by
  have e : angleT4=vChunks4.flatten :=
    align27 angleT4P0 angleT4P1 angleT4P2 angleT4P3 angleT4P4 angleT4P5 angleT4P6 angleT4P7 angleT4P8 angleT4P9 angleT4P10 angleT4P11 angleT4P12 angleT4P13 angleT4P14 angleT4P15 angleT4P16 angleT4P17 angleT4P18 angleT4P19 angleT4P20 angleT4P21 angleT4P22 angleT4P23 angleT4P24 angleT4P25 angleT4P26
  rewrite [e]
  exact columnF4.pack_eq

private theorem rowF5 : AtTime fMode 5 angleT5 (codeAt fCodes 5) := by
  have e : angleT5=vChunks5.flatten :=
    align27 angleT5P0 angleT5P1 angleT5P2 angleT5P3 angleT5P4 angleT5P5 angleT5P6 angleT5P7 angleT5P8 angleT5P9 angleT5P10 angleT5P11 angleT5P12 angleT5P13 angleT5P14 angleT5P15 angleT5P16 angleT5P17 angleT5P18 angleT5P19 angleT5P20 angleT5P21 angleT5P22 angleT5P23 angleT5P24 angleT5P25 angleT5P26
  rewrite [e]
  exact columnF5.pack_eq

private theorem rowF6 : AtTime fMode 6 angleT6 (codeAt fCodes 6) := by
  have e : angleT6=vChunks6.flatten :=
    align19 angleT6P0 angleT6P1 angleT6P2 angleT6P3 angleT6P4 angleT6P5 angleT6P6 angleT6P7 angleT6P8 angleT6P9 angleT6P10 angleT6P11 angleT6P12 angleT6P13 angleT6P14 angleT6P15 angleT6P16 angleT6P17 angleT6P18
  rewrite [e]
  exact columnF6.pack_eq

private theorem rowF7 : AtTime fMode 7 angleT7 (codeAt fCodes 7) := by
  have e : angleT7=vChunks7.flatten :=
    align14 angleT7P0 angleT7P1 angleT7P2 angleT7P3 angleT7P4 angleT7P5 angleT7P6 angleT7P7 angleT7P8 angleT7P9 angleT7P10 angleT7P11 angleT7P12 angleT7P13
  rewrite [e]
  exact columnF7.pack_eq

private theorem rowF8 : AtTime fMode 8 angleT8 (codeAt fCodes 8) := by
  have e : angleT8=vChunks8.flatten :=
    align8 angleT8P0 angleT8P1 angleT8P2 angleT8P3 angleT8P4 angleT8P5 angleT8P6 angleT8P7
  rewrite [e]
  exact columnF8.pack_eq

private theorem rowF9 : AtTime fMode 9 angleT9 (codeAt fCodes 9) := by
  have e : angleT9=vChunks9.flatten := by
    simp only [angleT9,vChunks9,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnF9.pack_eq

private theorem rowF10 : AtTime fMode 10 angleT10 (codeAt fCodes 10) := by
  have e : angleT10=vChunks10.flatten := by
    simp only [angleT10,vChunks10,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnF10.pack_eq

def fCol (j : ℤ) := clippedCodes (codeAt fCodes) j

theorem gather_f : Gather fRows fCol := by
  have h : Columns fMode (codeAt fCodes) 0 angleBins := (Columns.cons rowF0 (Columns.cons rowF1 (Columns.cons rowF2 (Columns.cons rowF3 (Columns.cons rowF4 (Columns.cons rowF5 (Columns.cons rowF6 (Columns.cons rowF7 (Columns.cons rowF8 (Columns.cons rowF9 (Columns.cons rowF10 (Columns.nil 11))))))))))))
  exact h.gather rfl

private theorem rowQ0 : AtTime qMode 0 (wordRow 11) (codeAt qCodes 0) :=
  columnQ0.pack_eq

private theorem rowQ1 : AtTime qMode 1 (wordRow 12) (codeAt qCodes 1) :=
  columnQ1.pack_eq

private theorem rowQ2 : AtTime qMode 2 (wordRow 13) (codeAt qCodes 2) :=
  columnQ2.pack_eq

private theorem rowQ3 : AtTime qMode 3 (wordRow 14) (codeAt qCodes 3) :=
  columnQ3.pack_eq

private theorem rowQ4 : AtTime qMode 4 (wordRow 15) (codeAt qCodes 4) :=
  columnQ4.pack_eq

private theorem rowQ5 : AtTime qMode 5 (wordRow 16) (codeAt qCodes 5) :=
  columnQ5.pack_eq

private theorem rowQ6 : AtTime qMode 6 (wordRow 17) (codeAt qCodes 6) :=
  columnQ6.pack_eq

private theorem rowQ7 : AtTime qMode 7 (wordRow 18) (codeAt qCodes 7) :=
  columnQ7.pack_eq

private theorem rowQ8 : AtTime qMode 8 (wordRow 19) (codeAt qCodes 8) :=
  columnQ8.pack_eq

private theorem rowQ9 : AtTime qMode 9 (wordRow 20) (codeAt qCodes 9) :=
  columnQ9.pack_eq

private theorem rowQ10 : AtTime qMode 10 (wordRow 21) (codeAt qCodes 10) :=
  columnQ10.pack_eq

def qCol (j : ℤ) := clippedCodes (codeAt qCodes) j

def qBins := [wordRow 11,wordRow 12,wordRow 13,wordRow 14,wordRow 15,wordRow 16,wordRow 17,wordRow 18,wordRow 19,wordRow 20,wordRow 21]

theorem gather_q : Gather qRows qCol := by
  have h : Columns qMode (codeAt qCodes) 0 qBins := (Columns.cons rowQ0 (Columns.cons rowQ1 (Columns.cons rowQ2 (Columns.cons rowQ3 (Columns.cons rowQ4 (Columns.cons rowQ5 (Columns.cons rowQ6 (Columns.cons rowQ7 (Columns.cons rowQ8 (Columns.cons rowQ9 (Columns.cons rowQ10 (Columns.nil 11))))))))))))
  have e : listQ=qBins.flatten := by simp only [listQ,qBins,List.flatten_cons,List.flatten_nil]
  rewrite [qRows,e]
  exact h.gather rfl

private theorem rowR0 : AtTime rMode 0 (wordRow 33) (codeAt rCodes 0) :=
  columnR0.pack_eq

private theorem rowR1 : AtTime rMode 1 (wordRow 34) (codeAt rCodes 1) :=
  columnR1.pack_eq

private theorem rowR2 : AtTime rMode 2 (wordRow 35) (codeAt rCodes 2) :=
  columnR2.pack_eq

private theorem rowR3 : AtTime rMode 3 (wordRow 36) (codeAt rCodes 3) :=
  columnR3.pack_eq

private theorem rowR4 : AtTime rMode 4 (wordRow 37) (codeAt rCodes 4) :=
  columnR4.pack_eq

private theorem rowR5 : AtTime rMode 5 (wordRow 38) (codeAt rCodes 5) :=
  columnR5.pack_eq

private theorem rowR6 : AtTime rMode 6 (wordRow 39) (codeAt rCodes 6) :=
  columnR6.pack_eq

private theorem rowR7 : AtTime rMode 7 (wordRow 40) (codeAt rCodes 7) :=
  columnR7.pack_eq

private theorem rowR8 : AtTime rMode 8 (wordRow 41) (codeAt rCodes 8) :=
  columnR8.pack_eq

private theorem rowR9 : AtTime rMode 9 (wordRow 42) (codeAt rCodes 9) :=
  columnR9.pack_eq

private theorem rowR10 : AtTime rMode 10 (wordRow 43) (codeAt rCodes 10) :=
  columnR10.pack_eq

def rCol (j : ℤ) := clippedCodes (codeAt rCodes) j

def rBins := [wordRow 33,wordRow 34,wordRow 35,wordRow 36,wordRow 37,wordRow 38,wordRow 39,wordRow 40,wordRow 41,wordRow 42,wordRow 43]

theorem gather_r : Gather rRows rCol := by
  have h : Columns rMode (codeAt rCodes) 0 rBins := (Columns.cons rowR0 (Columns.cons rowR1 (Columns.cons rowR2 (Columns.cons rowR3 (Columns.cons rowR4 (Columns.cons rowR5 (Columns.cons rowR6 (Columns.cons rowR7 (Columns.cons rowR8 (Columns.cons rowR9 (Columns.cons rowR10 (Columns.nil 11))))))))))))
  have e : listR=rBins.flatten := by simp only [listR,rBins,List.flatten_cons,List.flatten_nil]
  rewrite [rRows,e]
  exact h.gather rfl

private theorem rowA0 : BasisAt 0 angleT0 (codeAt aCodes 0) := by
  have e : angleT0=vChunks0.flatten :=
    align29 angleT0P0 angleT0P1 angleT0P2 angleT0P3 angleT0P4 angleT0P5 angleT0P6 angleT0P7 angleT0P8 angleT0P9 angleT0P10 angleT0P11 angleT0P12 angleT0P13 angleT0P14 angleT0P15 angleT0P16 angleT0P17 angleT0P18 angleT0P19 angleT0P20 angleT0P21 angleT0P22 angleT0P23 angleT0P24 angleT0P25 angleT0P26 angleT0P27 angleT0P28
  rewrite [e]
  exact columnA0.rate_eq

private theorem rowA1 : BasisAt 1 angleT1 (codeAt aCodes 1) := by
  have e : angleT1=vChunks1.flatten :=
    align29 angleT1P0 angleT1P1 angleT1P2 angleT1P3 angleT1P4 angleT1P5 angleT1P6 angleT1P7 angleT1P8 angleT1P9 angleT1P10 angleT1P11 angleT1P12 angleT1P13 angleT1P14 angleT1P15 angleT1P16 angleT1P17 angleT1P18 angleT1P19 angleT1P20 angleT1P21 angleT1P22 angleT1P23 angleT1P24 angleT1P25 angleT1P26 angleT1P27 angleT1P28
  rewrite [e]
  exact columnA1.rate_eq

private theorem rowA2 : BasisAt 2 angleT2 (codeAt aCodes 2) := by
  have e : angleT2=vChunks2.flatten :=
    align29 angleT2P0 angleT2P1 angleT2P2 angleT2P3 angleT2P4 angleT2P5 angleT2P6 angleT2P7 angleT2P8 angleT2P9 angleT2P10 angleT2P11 angleT2P12 angleT2P13 angleT2P14 angleT2P15 angleT2P16 angleT2P17 angleT2P18 angleT2P19 angleT2P20 angleT2P21 angleT2P22 angleT2P23 angleT2P24 angleT2P25 angleT2P26 angleT2P27 angleT2P28
  rewrite [e]
  exact columnA2.rate_eq

private theorem rowA3 : BasisAt 3 angleT3 (codeAt aCodes 3) := by
  have e : angleT3=vChunks3.flatten :=
    align28 angleT3P0 angleT3P1 angleT3P2 angleT3P3 angleT3P4 angleT3P5 angleT3P6 angleT3P7 angleT3P8 angleT3P9 angleT3P10 angleT3P11 angleT3P12 angleT3P13 angleT3P14 angleT3P15 angleT3P16 angleT3P17 angleT3P18 angleT3P19 angleT3P20 angleT3P21 angleT3P22 angleT3P23 angleT3P24 angleT3P25 angleT3P26 angleT3P27
  rewrite [e]
  exact columnA3.rate_eq

private theorem rowA4 : BasisAt 4 angleT4 (codeAt aCodes 4) := by
  have e : angleT4=vChunks4.flatten :=
    align27 angleT4P0 angleT4P1 angleT4P2 angleT4P3 angleT4P4 angleT4P5 angleT4P6 angleT4P7 angleT4P8 angleT4P9 angleT4P10 angleT4P11 angleT4P12 angleT4P13 angleT4P14 angleT4P15 angleT4P16 angleT4P17 angleT4P18 angleT4P19 angleT4P20 angleT4P21 angleT4P22 angleT4P23 angleT4P24 angleT4P25 angleT4P26
  rewrite [e]
  exact columnA4.rate_eq

private theorem rowA5 : BasisAt 5 angleT5 (codeAt aCodes 5) := by
  have e : angleT5=vChunks5.flatten :=
    align27 angleT5P0 angleT5P1 angleT5P2 angleT5P3 angleT5P4 angleT5P5 angleT5P6 angleT5P7 angleT5P8 angleT5P9 angleT5P10 angleT5P11 angleT5P12 angleT5P13 angleT5P14 angleT5P15 angleT5P16 angleT5P17 angleT5P18 angleT5P19 angleT5P20 angleT5P21 angleT5P22 angleT5P23 angleT5P24 angleT5P25 angleT5P26
  rewrite [e]
  exact columnA5.rate_eq

private theorem rowA6 : BasisAt 6 angleT6 (codeAt aCodes 6) := by
  have e : angleT6=vChunks6.flatten :=
    align19 angleT6P0 angleT6P1 angleT6P2 angleT6P3 angleT6P4 angleT6P5 angleT6P6 angleT6P7 angleT6P8 angleT6P9 angleT6P10 angleT6P11 angleT6P12 angleT6P13 angleT6P14 angleT6P15 angleT6P16 angleT6P17 angleT6P18
  rewrite [e]
  exact columnA6.rate_eq

private theorem rowA7 : BasisAt 7 angleT7 (codeAt aCodes 7) := by
  have e : angleT7=vChunks7.flatten :=
    align14 angleT7P0 angleT7P1 angleT7P2 angleT7P3 angleT7P4 angleT7P5 angleT7P6 angleT7P7 angleT7P8 angleT7P9 angleT7P10 angleT7P11 angleT7P12 angleT7P13
  rewrite [e]
  exact columnA7.rate_eq

private theorem rowA8 : BasisAt 8 angleT8 (codeAt aCodes 8) := by
  have e : angleT8=vChunks8.flatten :=
    align8 angleT8P0 angleT8P1 angleT8P2 angleT8P3 angleT8P4 angleT8P5 angleT8P6 angleT8P7
  rewrite [e]
  exact columnA8.rate_eq

private theorem rowA9 : BasisAt 9 angleT9 (codeAt aCodes 9) := by
  have e : angleT9=vChunks9.flatten := by
    simp only [angleT9,vChunks9,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnA9.rate_eq

private theorem rowA10 : BasisAt 10 angleT10 (codeAt aCodes 10) := by
  have e : angleT10=vChunks10.flatten := by
    simp only [angleT10,vChunks10,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnA10.rate_eq

def aCol (j : ℤ) := weightedCodes (codeAt aCodes) j 11 0

theorem gather_time : Gather timeRows aCol := by
  have h : BasisColumns (codeAt aCodes) 0 angleBins := (BasisColumns.cons rowA0 (BasisColumns.cons rowA1 (BasisColumns.cons rowA2 (BasisColumns.cons rowA3 (BasisColumns.cons rowA4 (BasisColumns.cons rowA5 (BasisColumns.cons rowA6 (BasisColumns.cons rowA7 (BasisColumns.cons rowA8 (BasisColumns.cons rowA9 (BasisColumns.cons rowA10 (BasisColumns.nil 11))))))))))))
  exact h.join


def thirdWord (j : ℤ) :=
  minus (minus (minus (minus (mul 2 (product vCol qCol j)) (mul 5 (product uCol wCol j)))
    (mul (2^59) (move 5400 (fCol j)))) (mul (2^59) (move 5400 (aCol j))))
      (mul (2^59) (move 5400 (rCol j)))
def thirdRead (j : ℤ) := read 320 21600 (realSquare (thirdWord j))

private theorem product_even (v w : ℤ→Code) (h : ∀j, v (-j)=v j) (g : ∀j, w (-j)=w j) (j : ℤ) :
    complex (product v w (-j)) = complex (product v w j) := by
  rw [product_sum,product_sum]
  refine Finset.sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at *
    omega
  · intro i _ k _ a
    omega
  · intro k hk
    refine ⟨-k,?_,neg_neg k⟩
    simp only [Finset.mem_Icc] at *
    omega
  · intro i _
    rw [show -j-i= -(j- -i) by abel,g,h]


theorem third_even (j : ℤ) : thirdRead (-j) = thirdRead j := by
  have v (i : ℤ) : vCol (-i)=vCol i := by simp [vCol,clippedCodes]
  have w (i : ℤ) : wCol (-i)=wCol i := by simp [wCol,clippedCodes]
  have u (i : ℤ) : uCol (-i)=uCol i := by simp [uCol,clippedCodes]
  have q (i : ℤ) : qCol (-i)=qCol i := by simp [qCol,clippedCodes]
  have f : fCol (-j)=fCol j := by simp [fCol,clippedCodes]
  have r : rCol (-j)=rCol j := by simp [rCol,clippedCodes]
  have a : aCol (-j)=aCol j := weighted_even _ _ _ _
  have e : complex (thirdWord (-j))=complex (thirdWord j) := by
    simp only [thirdWord,complex_minus,complex_mul,product_even vCol qCol v q,
      product_even uCol wCol u w,f,r,a]
  have b : realSquare (thirdWord (-j))=realSquare (thirdWord j) := by
    apply Int.cast_injective (α:=ℝ)
    rw [real_square,real_square,e]
  rw [thirdRead,thirdRead,b]

private theorem lifted {p : Series} {v : ℤ→Code} (h : Gather p v) (b : Box 10 5400 p) (j : ℤ) :
    pack p j 10800 320 = complex (move 5400 (v j)) := by
  rw [complex_move,←h j]
  exact pack_shift p j 5400 5400 320 (J:=10) (by norm_num;exact b)


theorem third_word (j : ℤ) : RowCheck thirdTest j (thirdRead j) := by
  have F : Box 10 5400 fRows := by
    rw [fRows_eq]
    exact (fourth_box.twist_closed _).mono le_rfl (by norm_num)
  have T : Box 10 5400 timeRows := by
    rw [time_eq]
    exact (archive_rate_box.twist_closed _).mono le_rfl (by norm_num)
  have R : Box 10 5400 rRows := by
    rw [rRows_eq]
    exact (checkedR.box 20).twist_closed _
  refine row_check (u:=thirdWord j) ?_ rfl
  simp only [thirdTest,pack_sub,pack_scale,gather_v.product_eq gather_q vRows_box qRows_box,
    gather_u.product_eq gather_w uRows_box wRows_box,lifted gather_f F,lifted gather_time T,
    lifted gather_r R,thirdWord,complex_minus,complex_mul]
  push_cast
  ring

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.third_word
