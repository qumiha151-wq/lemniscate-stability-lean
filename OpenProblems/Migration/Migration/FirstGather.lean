import Migration.EnergyGather
import Migration.ColumnsV0
import Migration.ColumnsV1
import Migration.ColumnsV2
import Migration.ColumnsU0
import Migration.ColumnsU1
import Migration.ColumnsU2

/-! The two actual input arrays, one row at a time. -/
noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords (wordRow listU)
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

private theorem rowV0 : AtTime vMode 0 angleT0 (codeAt slopeCodes 0) := by
  have eq : angleT0=vChunks0.flatten :=
    align29 angleT0P0 angleT0P1 angleT0P2 angleT0P3 angleT0P4 angleT0P5 angleT0P6 angleT0P7 angleT0P8 angleT0P9 angleT0P10 angleT0P11 angleT0P12 angleT0P13 angleT0P14 angleT0P15 angleT0P16 angleT0P17 angleT0P18 angleT0P19 angleT0P20 angleT0P21 angleT0P22 angleT0P23 angleT0P24 angleT0P25 angleT0P26 angleT0P27 angleT0P28
  rewrite [eq]
  exact columnV0.pack_eq

private theorem rowU0 : AtTime uMode 0 (wordRow 0) (codeAt squareCodes 0) :=
  columnU0.pack_eq

private theorem rowV1 : AtTime vMode 1 angleT1 (codeAt slopeCodes 1) := by
  have eq : angleT1=vChunks1.flatten :=
    align29 angleT1P0 angleT1P1 angleT1P2 angleT1P3 angleT1P4 angleT1P5 angleT1P6 angleT1P7 angleT1P8 angleT1P9 angleT1P10 angleT1P11 angleT1P12 angleT1P13 angleT1P14 angleT1P15 angleT1P16 angleT1P17 angleT1P18 angleT1P19 angleT1P20 angleT1P21 angleT1P22 angleT1P23 angleT1P24 angleT1P25 angleT1P26 angleT1P27 angleT1P28
  rewrite [eq]
  exact columnV1.pack_eq

private theorem rowU1 : AtTime uMode 1 (wordRow 1) (codeAt squareCodes 1) :=
  columnU1.pack_eq

private theorem rowV2 : AtTime vMode 2 angleT2 (codeAt slopeCodes 2) := by
  have eq : angleT2=vChunks2.flatten :=
    align29 angleT2P0 angleT2P1 angleT2P2 angleT2P3 angleT2P4 angleT2P5 angleT2P6 angleT2P7 angleT2P8 angleT2P9 angleT2P10 angleT2P11 angleT2P12 angleT2P13 angleT2P14 angleT2P15 angleT2P16 angleT2P17 angleT2P18 angleT2P19 angleT2P20 angleT2P21 angleT2P22 angleT2P23 angleT2P24 angleT2P25 angleT2P26 angleT2P27 angleT2P28
  rewrite [eq]
  exact columnV2.pack_eq

private theorem rowU2 : AtTime uMode 2 (wordRow 2) (codeAt squareCodes 2) :=
  columnU2.pack_eq

private theorem rowV3 : AtTime vMode 3 angleT3 (codeAt slopeCodes 3) := by
  have eq : angleT3=vChunks3.flatten :=
    align28 angleT3P0 angleT3P1 angleT3P2 angleT3P3 angleT3P4 angleT3P5 angleT3P6 angleT3P7 angleT3P8 angleT3P9 angleT3P10 angleT3P11 angleT3P12 angleT3P13 angleT3P14 angleT3P15 angleT3P16 angleT3P17 angleT3P18 angleT3P19 angleT3P20 angleT3P21 angleT3P22 angleT3P23 angleT3P24 angleT3P25 angleT3P26 angleT3P27
  rewrite [eq]
  exact columnV3.pack_eq

private theorem rowU3 : AtTime uMode 3 (wordRow 3) (codeAt squareCodes 3) :=
  columnU3.pack_eq

private theorem rowV4 : AtTime vMode 4 angleT4 (codeAt slopeCodes 4) := by
  have eq : angleT4=vChunks4.flatten :=
    align27 angleT4P0 angleT4P1 angleT4P2 angleT4P3 angleT4P4 angleT4P5 angleT4P6 angleT4P7 angleT4P8 angleT4P9 angleT4P10 angleT4P11 angleT4P12 angleT4P13 angleT4P14 angleT4P15 angleT4P16 angleT4P17 angleT4P18 angleT4P19 angleT4P20 angleT4P21 angleT4P22 angleT4P23 angleT4P24 angleT4P25 angleT4P26
  rewrite [eq]
  exact columnV4.pack_eq

private theorem rowU4 : AtTime uMode 4 (wordRow 4) (codeAt squareCodes 4) :=
  columnU4.pack_eq

private theorem rowV5 : AtTime vMode 5 angleT5 (codeAt slopeCodes 5) := by
  have eq : angleT5=vChunks5.flatten :=
    align27 angleT5P0 angleT5P1 angleT5P2 angleT5P3 angleT5P4 angleT5P5 angleT5P6 angleT5P7 angleT5P8 angleT5P9 angleT5P10 angleT5P11 angleT5P12 angleT5P13 angleT5P14 angleT5P15 angleT5P16 angleT5P17 angleT5P18 angleT5P19 angleT5P20 angleT5P21 angleT5P22 angleT5P23 angleT5P24 angleT5P25 angleT5P26
  rewrite [eq]
  exact columnV5.pack_eq

private theorem rowU5 : AtTime uMode 5 (wordRow 5) (codeAt squareCodes 5) :=
  columnU5.pack_eq

private theorem rowV6 : AtTime vMode 6 angleT6 (codeAt slopeCodes 6) := by
  have eq : angleT6=vChunks6.flatten :=
    align19 angleT6P0 angleT6P1 angleT6P2 angleT6P3 angleT6P4 angleT6P5 angleT6P6 angleT6P7 angleT6P8 angleT6P9 angleT6P10 angleT6P11 angleT6P12 angleT6P13 angleT6P14 angleT6P15 angleT6P16 angleT6P17 angleT6P18
  rewrite [eq]
  exact columnV6.pack_eq

private theorem rowU6 : AtTime uMode 6 (wordRow 6) (codeAt squareCodes 6) :=
  columnU6.pack_eq

private theorem rowV7 : AtTime vMode 7 angleT7 (codeAt slopeCodes 7) := by
  have eq : angleT7=vChunks7.flatten :=
    align14 angleT7P0 angleT7P1 angleT7P2 angleT7P3 angleT7P4 angleT7P5 angleT7P6 angleT7P7 angleT7P8 angleT7P9 angleT7P10 angleT7P11 angleT7P12 angleT7P13
  rewrite [eq]
  exact columnV7.pack_eq

private theorem rowU7 : AtTime uMode 7 (wordRow 7) (codeAt squareCodes 7) :=
  columnU7.pack_eq

private theorem rowV8 : AtTime vMode 8 angleT8 (codeAt slopeCodes 8) := by
  have eq : angleT8=vChunks8.flatten :=
    align8 angleT8P0 angleT8P1 angleT8P2 angleT8P3 angleT8P4 angleT8P5 angleT8P6 angleT8P7
  rewrite [eq]
  exact columnV8.pack_eq

private theorem rowU8 : AtTime uMode 8 (wordRow 8) (codeAt squareCodes 8) :=
  columnU8.pack_eq

private theorem rowV9 : AtTime vMode 9 angleT9 (codeAt slopeCodes 9) := by
  have eq : angleT9=vChunks9.flatten := by
    simp only [angleT9,vChunks9,List.flatten_cons,List.flatten_nil]
  rewrite [eq]
  exact columnV9.pack_eq

private theorem rowU9 : AtTime uMode 9 (wordRow 9) (codeAt squareCodes 9) :=
  columnU9.pack_eq

private theorem rowV10 : AtTime vMode 10 angleT10 (codeAt slopeCodes 10) := by
  have eq : angleT10=vChunks10.flatten := by
    simp only [angleT10,vChunks10,List.flatten_cons,List.flatten_nil]
  rewrite [eq]
  exact columnV10.pack_eq

private theorem rowU10 : AtTime uMode 10 (wordRow 10) (codeAt squareCodes 10) :=
  columnU10.pack_eq

def vCol (j : ℤ) := clippedCodes (codeAt slopeCodes) j
def uCol (j : ℤ) := clippedCodes (codeAt squareCodes) j

theorem gather_v : Gather vRows vCol := by
  have h : Columns vMode (codeAt slopeCodes) 0 angleBins := (Columns.cons rowV0 (Columns.cons rowV1 (Columns.cons rowV2 (Columns.cons rowV3 (Columns.cons rowV4 (Columns.cons rowV5 (Columns.cons rowV6 (Columns.cons rowV7 (Columns.cons rowV8 (Columns.cons rowV9 (Columns.cons rowV10 (Columns.nil 11))))))))))))
  exact h.gather rfl

def uBins := [wordRow 0,wordRow 1,wordRow 2,wordRow 3,wordRow 4,wordRow 5,wordRow 6,wordRow 7,wordRow 8,wordRow 9,wordRow 10]

theorem gather_u : Gather uRows uCol := by
  have h : Columns uMode (codeAt squareCodes) 0 uBins := (Columns.cons rowU0 (Columns.cons rowU1 (Columns.cons rowU2 (Columns.cons rowU3 (Columns.cons rowU4 (Columns.cons rowU5 (Columns.cons rowU6 (Columns.cons rowU7 (Columns.cons rowU8 (Columns.cons rowU9 (Columns.cons rowU10 (Columns.nil 11))))))))))))
  have e : listU=uBins.flatten := by
    simp only [listU,uBins,List.flatten_cons,List.flatten_nil]
  rewrite [uRows,e]
  exact h.gather rfl

theorem pack_shift (p : Series) (j : ℤ) (n m w : ℕ) {J : ℤ} (h : Box J n p) :
    pack p j (n+m) w = pack p j n w * ↑(((2:ℝ)^w)^m) := by
  unfold pack
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have e : exponent (n+m) a = exponent n a+m := by
    have bound := abs_le.mp (h _ ha).2
    simp only [exponent]
    omega
  rw [e,pow_add,Complex.ofReal_mul,mul_assoc]

def firstWord (j : ℤ) := minus (EnergyInput.product vCol vCol j) (EnergyInput.mul (2^58) (move 5400 (uCol j)))
def firstRead (j : ℤ) := read 320 21600 (realSquare (firstWord j))

private theorem v_even (j : ℤ) : vCol (-j)=vCol j := by
  simp only [vCol,clippedCodes,Int.natAbs_neg]

private theorem u_even (j : ℤ) : uCol (-j)=uCol j := by
  simp only [uCol,clippedCodes,Int.natAbs_neg]

theorem first_even (j : ℤ) : firstRead (-j)=firstRead j := by
  have e : complex (EnergyInput.product vCol vCol (-j)) =
      complex (EnergyInput.product vCol vCol j) := by
    rw [product_sum,product_sum]
    refine Finset.sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at *
      omega
    · intro i _ k _ h
      omega
    · intro k hk
      refine ⟨-k,?_,neg_neg k⟩
      simp only [Finset.mem_Icc] at *
      omega
    · intro i _
      rw [show -j-i = -(j- -i) by abel,v_even,v_even]
  have f : complex (firstWord (-j))=complex (firstWord j) := by
    simp only [firstWord,complex_minus,e,u_even]
  have s : realSquare (firstWord (-j))=realSquare (firstWord j) := by
    apply Int.cast_injective (α:=ℝ)
    rw [real_square,real_square,f]
  rw [firstRead,firstRead,s]

theorem first_word (j : ℤ) : RowCheck firstTest j (firstRead j) := by
  refine row_check (u:=firstWord j) ?_ rfl
  rw [firstTest,pack_sub,gather_v.product_eq gather_v vRows_box vRows_box,pack_scale]
  have s : pack uRows j 10800 320 =
      complex (move 5400 (uCol j)) := by
    rw [complex_move,←gather_u j]
    exact pack_shift uRows j 5400 5400 320 (J:=10) (by norm_num; exact uRows_box)
  rw [s,firstWord,complex_minus,complex_mul]
  push_cast
  ring

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.first_word
