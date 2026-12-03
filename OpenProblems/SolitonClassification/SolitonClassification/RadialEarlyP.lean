import SolitonClassification.SixfoldActualCurvature
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
noncomputable section
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
private theorem check0 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b0 := by decide +kernel
private theorem check1 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b1 := by decide +kernel
private theorem check2 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b2 := by decide +kernel
private theorem check3 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b3 := by decide +kernel
private theorem check4 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b4 := by decide +kernel
private theorem check5 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b5 := by decide +kernel
private theorem check6 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b6 := by decide +kernel
private theorem check7 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b7 := by decide +kernel
private theorem check8 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b8 := by decide +kernel
private theorem check9 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b9 := by decide +kernel
private theorem check10 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b10 := by decide +kernel
private theorem check11 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB000.b11 := by decide +kernel
private theorem check12 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b12 := by decide +kernel
private theorem check13 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b13 := by decide +kernel
private theorem check14 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b14 := by decide +kernel
private theorem check15 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b15 := by decide +kernel
private theorem check16 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b16 := by decide +kernel
private theorem check17 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b17 := by decide +kernel
private theorem check18 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b18 := by decide +kernel
private theorem check19 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b19 := by decide +kernel
private theorem check20 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b20 := by decide +kernel
private theorem check21 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b21 := by decide +kernel
private theorem check22 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b22 := by decide +kernel
private theorem check23 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b23 := by decide +kernel
private theorem check24 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b24 := by decide +kernel
private theorem check25 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b25 := by decide +kernel
private theorem check26 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b26 := by decide +kernel
private theorem check27 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b27 := by decide +kernel
private theorem check28 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b28 := by decide +kernel
private theorem check29 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b29 := by decide +kernel
private theorem check30 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b30 := by decide +kernel
private theorem check31 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b31 := by decide +kernel
private theorem check32 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b32 := by decide +kernel
private theorem check33 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b33 := by decide +kernel
private theorem check34 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b34 := by decide +kernel
private theorem check35 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b35 := by decide +kernel
private theorem check36 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b36 := by decide +kernel
private theorem check37 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b37 := by decide +kernel
private theorem check38 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b38 := by decide +kernel
private theorem check39 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b39 := by decide +kernel
private theorem check40 : nodeTest 2 75 (-310/100) (-180/100) SixfoldBroadB012.b40 := by decide +kernel
private theorem row0 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b0 SixfoldBroadB000.b1 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s0 check0 check1
private theorem row1 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b1 SixfoldBroadB000.b2 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s1 check1 check2
private theorem row2 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b2 SixfoldBroadB000.b3 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s2 check2 check3
private theorem row3 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b3 SixfoldBroadB000.b4 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s3 check3 check4
private theorem row4 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b4 SixfoldBroadB000.b5 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s4 check4 check5
private theorem row5 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b5 SixfoldBroadB000.b6 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s5 check5 check6
private theorem row6 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b6 SixfoldBroadB000.b7 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s6 check6 check7
private theorem row7 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b7 SixfoldBroadB000.b8 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s7 check7 check8
private theorem row8 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b8 SixfoldBroadB000.b9 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s8 check8 check9
private theorem row9 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b9 SixfoldBroadB000.b10 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s9 check9 check10
private theorem row10 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b10 SixfoldBroadB000.b11 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s10 check10 check11
private theorem row11 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b11 SixfoldBroadB012.b12 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB000.s11 check11 check12
private theorem row12 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b12 SixfoldBroadB012.b13 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s12 check12 check13
private theorem row13 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b13 SixfoldBroadB012.b14 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s13 check13 check14
private theorem row14 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b14 SixfoldBroadB012.b15 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s14 check14 check15
private theorem row15 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b15 SixfoldBroadB012.b16 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s15 check15 check16
private theorem row16 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b16 SixfoldBroadB012.b17 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s16 check16 check17
private theorem row17 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b17 SixfoldBroadB012.b18 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s17 check17 check18
private theorem row18 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b18 SixfoldBroadB012.b19 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s18 check18 check19
private theorem row19 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b19 SixfoldBroadB012.b20 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s19 check19 check20
private theorem row20 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b20 SixfoldBroadB012.b21 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s20 check20 check21
private theorem row21 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b21 SixfoldBroadB012.b22 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s21 check21 check22
private theorem row22 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b22 SixfoldBroadB012.b23 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s22 check22 check23
private theorem row23 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b23 SixfoldBroadB012.b24 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s23 check23 check24
private theorem row24 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b24 SixfoldBroadB012.b25 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s24 check24 check25
private theorem row25 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b25 SixfoldBroadB012.b26 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s25 check25 check26
private theorem row26 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b26 SixfoldBroadB012.b27 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s26 check26 check27
private theorem row27 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b27 SixfoldBroadB012.b28 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s27 check27 check28
private theorem row28 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b28 SixfoldBroadB012.b29 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s28 check28 check29
private theorem row29 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b29 SixfoldBroadB012.b30 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s29 check29 check30
private theorem row30 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b30 SixfoldBroadB012.b31 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s30 check30 check31
private theorem row31 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b31 SixfoldBroadB012.b32 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s31 check31 check32
private theorem row32 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b32 SixfoldBroadB012.b33 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s32 check32 check33
private theorem row33 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b33 SixfoldBroadB012.b34 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s33 check33 check34
private theorem row34 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b34 SixfoldBroadB012.b35 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s34 check34 check35
private theorem row35 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b35 SixfoldBroadB012.b36 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s35 check35 check36
private theorem row36 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b36 SixfoldBroadB012.b37 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s36 check36 check37
private theorem row37 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b37 SixfoldBroadB012.b38 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s37 check37 check38
private theorem row38 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b38 SixfoldBroadB012.b39 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s38 check38 check39
private theorem row39 : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB012.b39 SixfoldBroadB012.b40 (broadStep:ℝ) :=
  CoordinateChain.single (speed:=75) (by norm_num [coordinateSpeed]; rfl) SixfoldBroadB012.s39 check39 check40
private theorem series : CoordinateChain 2 (-310/100) (-180/100) SixfoldBroadB000.b0 SixfoldBroadB012.b40 (mark 40-mark 0) := by
  convert! (((((((((((((((((((((((((((((((((((((((row0).join row1).join row2).join row3).join row4).join row5).join row6).join row7).join row8).join row9).join row10).join row11).join row12).join row13).join row14).join row15).join row16).join row17).join row18).join row19).join row20).join row21).join row22).join row23).join row24).join row25).join row26).join row27).join row28).join row29).join row30).join row31).join row32).join row33).join row34).join row35).join row36).join row37).join row38).join row39 using 1
  norm_num [mark];ring
theorem radialEarlyP {u : Triple} (hu : u∈box) {s : ℝ} (hs : s∈Icc (mark 0) (mark 40)) :
    rotatingTrajectory (seed u) s 2∈Icc (-310/100:ℝ) (-180/100:ℝ) := by
  have b:=series.bounds _ (node0 _ (expanded_start hu)) (s-mark 0) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  change Flow s (seed u) _ ∈ _
  norm_num only [←flow_restart,add_sub_cancel_left,add_sub_cancel] at b
  norm_num at b ⊢;exact b
#print axioms radialEarlyP
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
