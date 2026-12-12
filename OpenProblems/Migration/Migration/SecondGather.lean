import Migration.FirstGather
import Migration.SecondReady
import Migration.ColumnsW0
import Migration.ColumnsW1
import Migration.ColumnsD0
import Migration.ColumnsD1
import Migration.ColumnsM0

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords (wordRow listQ listM checkedM checkedQ)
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

private theorem rowW0 : AtTime wMode 0 angleT0 (codeAt wCodes 0) := by
  have e : angleT0=vChunks0.flatten :=
    align29 angleT0P0 angleT0P1 angleT0P2 angleT0P3 angleT0P4 angleT0P5 angleT0P6 angleT0P7 angleT0P8 angleT0P9 angleT0P10 angleT0P11 angleT0P12 angleT0P13 angleT0P14 angleT0P15 angleT0P16 angleT0P17 angleT0P18 angleT0P19 angleT0P20 angleT0P21 angleT0P22 angleT0P23 angleT0P24 angleT0P25 angleT0P26 angleT0P27 angleT0P28
  rewrite [e]
  exact columnW0.pack_eq

private theorem rowW1 : AtTime wMode 1 angleT1 (codeAt wCodes 1) := by
  have e : angleT1=vChunks1.flatten :=
    align29 angleT1P0 angleT1P1 angleT1P2 angleT1P3 angleT1P4 angleT1P5 angleT1P6 angleT1P7 angleT1P8 angleT1P9 angleT1P10 angleT1P11 angleT1P12 angleT1P13 angleT1P14 angleT1P15 angleT1P16 angleT1P17 angleT1P18 angleT1P19 angleT1P20 angleT1P21 angleT1P22 angleT1P23 angleT1P24 angleT1P25 angleT1P26 angleT1P27 angleT1P28
  rewrite [e]
  exact columnW1.pack_eq

private theorem rowW2 : AtTime wMode 2 angleT2 (codeAt wCodes 2) := by
  have e : angleT2=vChunks2.flatten :=
    align29 angleT2P0 angleT2P1 angleT2P2 angleT2P3 angleT2P4 angleT2P5 angleT2P6 angleT2P7 angleT2P8 angleT2P9 angleT2P10 angleT2P11 angleT2P12 angleT2P13 angleT2P14 angleT2P15 angleT2P16 angleT2P17 angleT2P18 angleT2P19 angleT2P20 angleT2P21 angleT2P22 angleT2P23 angleT2P24 angleT2P25 angleT2P26 angleT2P27 angleT2P28
  rewrite [e]
  exact columnW2.pack_eq

private theorem rowW3 : AtTime wMode 3 angleT3 (codeAt wCodes 3) := by
  have e : angleT3=vChunks3.flatten :=
    align28 angleT3P0 angleT3P1 angleT3P2 angleT3P3 angleT3P4 angleT3P5 angleT3P6 angleT3P7 angleT3P8 angleT3P9 angleT3P10 angleT3P11 angleT3P12 angleT3P13 angleT3P14 angleT3P15 angleT3P16 angleT3P17 angleT3P18 angleT3P19 angleT3P20 angleT3P21 angleT3P22 angleT3P23 angleT3P24 angleT3P25 angleT3P26 angleT3P27
  rewrite [e]
  exact columnW3.pack_eq

private theorem rowW4 : AtTime wMode 4 angleT4 (codeAt wCodes 4) := by
  have e : angleT4=vChunks4.flatten :=
    align27 angleT4P0 angleT4P1 angleT4P2 angleT4P3 angleT4P4 angleT4P5 angleT4P6 angleT4P7 angleT4P8 angleT4P9 angleT4P10 angleT4P11 angleT4P12 angleT4P13 angleT4P14 angleT4P15 angleT4P16 angleT4P17 angleT4P18 angleT4P19 angleT4P20 angleT4P21 angleT4P22 angleT4P23 angleT4P24 angleT4P25 angleT4P26
  rewrite [e]
  exact columnW4.pack_eq

private theorem rowW5 : AtTime wMode 5 angleT5 (codeAt wCodes 5) := by
  have e : angleT5=vChunks5.flatten :=
    align27 angleT5P0 angleT5P1 angleT5P2 angleT5P3 angleT5P4 angleT5P5 angleT5P6 angleT5P7 angleT5P8 angleT5P9 angleT5P10 angleT5P11 angleT5P12 angleT5P13 angleT5P14 angleT5P15 angleT5P16 angleT5P17 angleT5P18 angleT5P19 angleT5P20 angleT5P21 angleT5P22 angleT5P23 angleT5P24 angleT5P25 angleT5P26
  rewrite [e]
  exact columnW5.pack_eq

private theorem rowW6 : AtTime wMode 6 angleT6 (codeAt wCodes 6) := by
  have e : angleT6=vChunks6.flatten :=
    align19 angleT6P0 angleT6P1 angleT6P2 angleT6P3 angleT6P4 angleT6P5 angleT6P6 angleT6P7 angleT6P8 angleT6P9 angleT6P10 angleT6P11 angleT6P12 angleT6P13 angleT6P14 angleT6P15 angleT6P16 angleT6P17 angleT6P18
  rewrite [e]
  exact columnW6.pack_eq

private theorem rowW7 : AtTime wMode 7 angleT7 (codeAt wCodes 7) := by
  have e : angleT7=vChunks7.flatten :=
    align14 angleT7P0 angleT7P1 angleT7P2 angleT7P3 angleT7P4 angleT7P5 angleT7P6 angleT7P7 angleT7P8 angleT7P9 angleT7P10 angleT7P11 angleT7P12 angleT7P13
  rewrite [e]
  exact columnW7.pack_eq

private theorem rowW8 : AtTime wMode 8 angleT8 (codeAt wCodes 8) := by
  have e : angleT8=vChunks8.flatten :=
    align8 angleT8P0 angleT8P1 angleT8P2 angleT8P3 angleT8P4 angleT8P5 angleT8P6 angleT8P7
  rewrite [e]
  exact columnW8.pack_eq

private theorem rowW9 : AtTime wMode 9 angleT9 (codeAt wCodes 9) := by
  have e : angleT9=vChunks9.flatten := by
    simp only [angleT9,vChunks9,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnW9.pack_eq

private theorem rowW10 : AtTime wMode 10 angleT10 (codeAt wCodes 10) := by
  have e : angleT10=vChunks10.flatten := by
    simp only [angleT10,vChunks10,List.flatten_cons,List.flatten_nil]
  rewrite [e]
  exact columnW10.pack_eq

def wCol (j : ℤ) := clippedCodes (codeAt wCodes) j

theorem gather_w : Gather wRows wCol := by
  have h : Columns wMode (codeAt wCodes) 0 angleBins := (Columns.cons rowW0 (Columns.cons rowW1 (Columns.cons rowW2 (Columns.cons rowW3 (Columns.cons rowW4 (Columns.cons rowW5 (Columns.cons rowW6 (Columns.cons rowW7 (Columns.cons rowW8 (Columns.cons rowW9 (Columns.cons rowW10 (Columns.nil 11))))))))))))
  exact h.gather rfl

private theorem rowD0 : AtTime dMode 0 (wordRow 11) (codeAt dCodes 0) :=
  columnD0.pack_eq

private theorem rowD1 : AtTime dMode 1 (wordRow 12) (codeAt dCodes 1) :=
  columnD1.pack_eq

private theorem rowD2 : AtTime dMode 2 (wordRow 13) (codeAt dCodes 2) :=
  columnD2.pack_eq

private theorem rowD3 : AtTime dMode 3 (wordRow 14) (codeAt dCodes 3) :=
  columnD3.pack_eq

private theorem rowD4 : AtTime dMode 4 (wordRow 15) (codeAt dCodes 4) :=
  columnD4.pack_eq

private theorem rowD5 : AtTime dMode 5 (wordRow 16) (codeAt dCodes 5) :=
  columnD5.pack_eq

private theorem rowD6 : AtTime dMode 6 (wordRow 17) (codeAt dCodes 6) :=
  columnD6.pack_eq

private theorem rowD7 : AtTime dMode 7 (wordRow 18) (codeAt dCodes 7) :=
  columnD7.pack_eq

private theorem rowD8 : AtTime dMode 8 (wordRow 19) (codeAt dCodes 8) :=
  columnD8.pack_eq

private theorem rowD9 : AtTime dMode 9 (wordRow 20) (codeAt dCodes 9) :=
  columnD9.pack_eq

private theorem rowD10 : AtTime dMode 10 (wordRow 21) (codeAt dCodes 10) :=
  columnD10.pack_eq

def dCol (j : ℤ) := clippedCodes (codeAt dCodes) j

def dBins := [wordRow 11,wordRow 12,wordRow 13,wordRow 14,wordRow 15,wordRow 16,wordRow 17,wordRow 18,wordRow 19,wordRow 20,wordRow 21]

theorem gather_d : Gather dRows dCol := by
  have h : Columns dMode (codeAt dCodes) 0 dBins := (Columns.cons rowD0 (Columns.cons rowD1 (Columns.cons rowD2 (Columns.cons rowD3 (Columns.cons rowD4 (Columns.cons rowD5 (Columns.cons rowD6 (Columns.cons rowD7 (Columns.cons rowD8 (Columns.cons rowD9 (Columns.cons rowD10 (Columns.nil 11))))))))))))
  have e : listQ=dBins.flatten := by simp only [listQ,dBins,List.flatten_cons,List.flatten_nil]
  rewrite [dRows,e]
  exact h.gather rfl

private theorem rowM0 : AtTime qMode 0 (wordRow 22) (codeAt mCodes 0) :=
  columnM0.pack_eq

private theorem rowM1 : AtTime qMode 1 (wordRow 23) (codeAt mCodes 1) :=
  columnM1.pack_eq

private theorem rowM2 : AtTime qMode 2 (wordRow 24) (codeAt mCodes 2) :=
  columnM2.pack_eq

private theorem rowM3 : AtTime qMode 3 (wordRow 25) (codeAt mCodes 3) :=
  columnM3.pack_eq

private theorem rowM4 : AtTime qMode 4 (wordRow 26) (codeAt mCodes 4) :=
  columnM4.pack_eq

private theorem rowM5 : AtTime qMode 5 (wordRow 27) (codeAt mCodes 5) :=
  columnM5.pack_eq

private theorem rowM6 : AtTime qMode 6 (wordRow 28) (codeAt mCodes 6) :=
  columnM6.pack_eq

private theorem rowM7 : AtTime qMode 7 (wordRow 29) (codeAt mCodes 7) :=
  columnM7.pack_eq

private theorem rowM8 : AtTime qMode 8 (wordRow 30) (codeAt mCodes 8) :=
  columnM8.pack_eq

private theorem rowM9 : AtTime qMode 9 (wordRow 31) (codeAt mCodes 9) :=
  columnM9.pack_eq

private theorem rowM10 : AtTime qMode 10 (wordRow 32) (codeAt mCodes 10) :=
  columnM10.pack_eq

def mCol (j : ℤ) := clippedCodes (codeAt mCodes) j

def mBins := [wordRow 22,wordRow 23,wordRow 24,wordRow 25,wordRow 26,wordRow 27,wordRow 28,wordRow 29,wordRow 30,wordRow 31,wordRow 32]

theorem gather_m : Gather mRows mCol := by
  have h : Columns qMode (codeAt mCodes) 0 mBins := (Columns.cons rowM0 (Columns.cons rowM1 (Columns.cons rowM2 (Columns.cons rowM3 (Columns.cons rowM4 (Columns.cons rowM5 (Columns.cons rowM6 (Columns.cons rowM7 (Columns.cons rowM8 (Columns.cons rowM9 (Columns.cons rowM10 (Columns.nil 11))))))))))))
  have e : listM=mBins.flatten := by simp only [listM,mBins,List.flatten_cons,List.flatten_nil,List.append_assoc]
  rewrite [mRows,e]
  exact h.gather rfl


def secondWord (j : ℤ) :=
  minus (minus (minus (mul 2 (product wCol wCol j)) (product uCol uCol j))
    (mul (2^59) (move 5400 (mCol j)))) (mul (2^59) (move 5400 (dCol j)))
def secondRead (j : ℤ) := read 320 21600 (realSquare (secondWord j))

private theorem product_even (v : ℤ→Code) (h : ∀j, v (-j)=v j) (j : ℤ) :
    complex (product v v (-j)) = complex (product v v j) := by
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
    rw [show -j-i= -(j- -i) by abel,h,h]

theorem second_even (j : ℤ) : secondRead (-j) = secondRead j := by
  have w (i : ℤ) : wCol (-i)=wCol i := by simp [wCol,clippedCodes]
  have u (i : ℤ) : uCol (-i)=uCol i := by simp [uCol,clippedCodes]
  have m : mCol (-j)=mCol j := by simp [mCol,clippedCodes]
  have d : dCol (-j)=dCol j := by simp [dCol,clippedCodes]
  have e : complex (secondWord (-j))=complex (secondWord j) := by
    simp only [secondWord,complex_minus,complex_mul,product_even wCol w,product_even uCol u,m,d]
  have f : realSquare (secondWord (-j))=realSquare (secondWord j) := by
    apply Int.cast_injective (α:=ℝ)
    rw [real_square,real_square,e]
  rw [secondRead,secondRead,f]

private theorem lifted {p : Series} {v : ℤ→Code} (h : Gather p v) (b : Box 10 5400 p) (j : ℤ) :
    pack p j 10800 320 = complex (move 5400 (v j)) := by
  rw [complex_move,←h j]
  exact pack_shift p j 5400 5400 320 (J:=10) (by norm_num;exact b)

theorem second_word (j : ℤ) : RowCheck secondTest j (secondRead j) := by
  have M : Box 10 5400 mRows := by
    rw [mRows_eq]
    exact ((checkedM.box 41).twist_closed _).mono le_rfl (by norm_num)
  have P : Box 10 5400 dRows := by
    rw [dRows_eq]
    exact ((checkedQ.box 41).twist_closed _).twist_closed _
  refine row_check (u:=secondWord j) ?_ rfl
  simp only [secondTest,pack_sub,pack_scale,gather_w.product_eq gather_w wRows_box wRows_box,
    gather_u.product_eq gather_u uRows_box uRows_box,lifted gather_m M,lifted gather_d P,
    secondWord,complex_minus,complex_mul]
  push_cast
  ring

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.second_word
