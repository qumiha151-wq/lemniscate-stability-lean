import SolitonClassification.SixfoldArcRange
import SolitonClassification.SixfoldBroadB000
import SolitonClassification.SixfoldBroadB012
import SolitonClassification.SixfoldBroadB066
import SolitonClassification.SixfoldBroadB120
import SolitonClassification.SixfoldBroadB174
import SolitonClassification.SixfoldBroadB228
import SolitonClassification.SixfoldBroadB282
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
noncomputable section
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
def mark (j : ℕ) : ℝ := (j:ℝ)*(broadStep:ℝ)
theorem mark_mono : Monotone mark := by
  intro i j hij;apply mul_le_mul_of_nonneg_right (by exact_mod_cast hij)
  exact_mod_cast broadStep_valid.1
theorem mark_pos : 0<(broadStep:ℝ) := by norm_num [broadStep]
theorem node0 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB000.b0 (Flow (mark 0) a) := by
  rw [show SixfoldBroadB000.b0=broadStart by rfl]
  simpa only [mark,Nat.cast_zero,zero_mul,Flow,supportFlow_zero] using ha
private theorem angleCell0 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b0 SixfoldBroadB000.b1 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s0 (by decide +kernel)
private theorem angleCell1 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b1 SixfoldBroadB000.b2 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s1 (by decide +kernel)
private theorem angleCell2 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b2 SixfoldBroadB000.b3 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s2 (by decide +kernel)
private theorem angleCell3 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b3 SixfoldBroadB000.b4 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s3 (by decide +kernel)
private theorem angleCell4 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b4 SixfoldBroadB000.b5 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s4 (by decide +kernel)
private theorem angleCell5 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b5 SixfoldBroadB000.b6 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s5 (by decide +kernel)
private theorem angleCell6 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b6 SixfoldBroadB000.b7 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s6 (by decide +kernel)
private theorem angleCell7 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b7 SixfoldBroadB000.b8 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s7 (by decide +kernel)
private theorem angleCell8 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b8 SixfoldBroadB000.b9 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s8 (by decide +kernel)
private theorem angleCell9 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b9 SixfoldBroadB000.b10 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s9 (by decide +kernel)
private theorem angleCell10 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b10 SixfoldBroadB000.b11 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s10 (by decide +kernel)
private theorem angleCell11 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b11 SixfoldBroadB012.b12 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB000.s11 (by decide +kernel)
private theorem angleCell12 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b12 SixfoldBroadB012.b13 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s12 (by decide +kernel)
private theorem angleCell13 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b13 SixfoldBroadB012.b14 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s13 (by decide +kernel)
private theorem angleCell14 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b14 SixfoldBroadB012.b15 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s14 (by decide +kernel)
private theorem angleCell15 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b15 SixfoldBroadB012.b16 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s15 (by decide +kernel)
private theorem angleCell16 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b16 SixfoldBroadB012.b17 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s16 (by decide +kernel)
private theorem angleCell17 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b17 SixfoldBroadB012.b18 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s17 (by decide +kernel)
private theorem angleCell18 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b18 SixfoldBroadB012.b19 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s18 (by decide +kernel)
private theorem angleCell19 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b19 SixfoldBroadB012.b20 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s19 (by decide +kernel)
private theorem angleCell20 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b20 SixfoldBroadB012.b21 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s20 (by decide +kernel)
private theorem angleCell21 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b21 SixfoldBroadB012.b22 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s21 (by decide +kernel)
private theorem angleCell22 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b22 SixfoldBroadB012.b23 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s22 (by decide +kernel)
private theorem angleCell23 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b23 SixfoldBroadB012.b24 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s23 (by decide +kernel)
private theorem angleCell24 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b24 SixfoldBroadB012.b25 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s24 (by decide +kernel)
private theorem angleCell25 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b25 SixfoldBroadB012.b26 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s25 (by decide +kernel)
private theorem angleCell26 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b26 SixfoldBroadB012.b27 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s26 (by decide +kernel)
private theorem angleCell27 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b27 SixfoldBroadB012.b28 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s27 (by decide +kernel)
private theorem angleCell28 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b28 SixfoldBroadB012.b29 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s28 (by decide +kernel)
private theorem angleCell29 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b29 SixfoldBroadB012.b30 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s29 (by decide +kernel)
private theorem angleCell30 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b30 SixfoldBroadB012.b31 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s30 (by decide +kernel)
private theorem angleCell31 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b31 SixfoldBroadB012.b32 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s31 (by decide +kernel)
private theorem angleCell32 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b32 SixfoldBroadB012.b33 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s32 (by decide +kernel)
private theorem angleCell33 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b33 SixfoldBroadB012.b34 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s33 (by decide +kernel)
private theorem angleCell34 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b34 SixfoldBroadB012.b35 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s34 (by decide +kernel)
private theorem angleCell35 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b35 SixfoldBroadB012.b36 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s35 (by decide +kernel)
private theorem angleCell36 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b36 SixfoldBroadB012.b37 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s36 (by decide +kernel)
private theorem angleCell37 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b37 SixfoldBroadB012.b38 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s37 (by decide +kernel)
private theorem angleCell38 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b38 SixfoldBroadB012.b39 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s38 (by decide +kernel)
private theorem angleCell39 : AngleChain (-7/100) (100/100) SixfoldBroadB012.b39 SixfoldBroadB012.b40 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s39 (by decide +kernel)
private theorem sub0 : AngleChain (-7/100) (100/100) SixfoldBroadB000.b0 SixfoldBroadB012.b40 (mark 40-mark 0) := by
  convert! (((((((((((((((((((((((((((((((((((((((angleCell0).join angleCell1).join angleCell2).join angleCell3).join angleCell4).join angleCell5).join angleCell6).join angleCell7).join angleCell8).join angleCell9).join angleCell10).join angleCell11).join angleCell12).join angleCell13).join angleCell14).join angleCell15).join angleCell16).join angleCell17).join angleCell18).join angleCell19).join angleCell20).join angleCell21).join angleCell22).join angleCell23).join angleCell24).join angleCell25).join angleCell26).join angleCell27).join angleCell28).join angleCell29).join angleCell30).join angleCell31).join angleCell32).join angleCell33).join angleCell34).join angleCell35).join angleCell36).join angleCell37).join angleCell38).join angleCell39 using 1
  norm_num [mark]; ring
theorem node40 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB012.b40 (Flow (mark 40) a) := by
  have r := sub0.endpoint _ (node0 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles0 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 0) (mark 40)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (100/100:ℝ) := by
  have r := angle_after_prefix node0 sub0 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell40 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b40 SixfoldBroadB012.b41 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s40 (by decide +kernel)
private theorem angleCell41 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b41 SixfoldBroadB012.b42 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s41 (by decide +kernel)
private theorem angleCell42 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b42 SixfoldBroadB012.b43 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s42 (by decide +kernel)
private theorem angleCell43 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b43 SixfoldBroadB012.b44 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s43 (by decide +kernel)
private theorem angleCell44 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b44 SixfoldBroadB012.b45 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s44 (by decide +kernel)
private theorem angleCell45 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b45 SixfoldBroadB012.b46 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s45 (by decide +kernel)
private theorem angleCell46 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b46 SixfoldBroadB012.b47 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s46 (by decide +kernel)
private theorem angleCell47 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b47 SixfoldBroadB012.b48 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s47 (by decide +kernel)
private theorem angleCell48 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b48 SixfoldBroadB012.b49 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s48 (by decide +kernel)
private theorem angleCell49 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b49 SixfoldBroadB012.b50 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s49 (by decide +kernel)
private theorem angleCell50 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b50 SixfoldBroadB012.b51 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s50 (by decide +kernel)
private theorem angleCell51 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b51 SixfoldBroadB012.b52 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s51 (by decide +kernel)
private theorem angleCell52 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b52 SixfoldBroadB012.b53 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s52 (by decide +kernel)
private theorem angleCell53 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b53 SixfoldBroadB012.b54 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s53 (by decide +kernel)
private theorem angleCell54 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b54 SixfoldBroadB012.b55 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s54 (by decide +kernel)
private theorem angleCell55 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b55 SixfoldBroadB012.b56 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s55 (by decide +kernel)
private theorem angleCell56 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b56 SixfoldBroadB012.b57 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s56 (by decide +kernel)
private theorem angleCell57 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b57 SixfoldBroadB012.b58 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s57 (by decide +kernel)
private theorem angleCell58 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b58 SixfoldBroadB012.b59 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s58 (by decide +kernel)
private theorem angleCell59 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b59 SixfoldBroadB012.b60 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s59 (by decide +kernel)
private theorem angleCell60 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b60 SixfoldBroadB012.b61 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s60 (by decide +kernel)
private theorem angleCell61 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b61 SixfoldBroadB012.b62 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s61 (by decide +kernel)
private theorem angleCell62 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b62 SixfoldBroadB012.b63 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s62 (by decide +kernel)
private theorem angleCell63 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b63 SixfoldBroadB012.b64 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s63 (by decide +kernel)
private theorem angleCell64 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b64 SixfoldBroadB012.b65 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s64 (by decide +kernel)
private theorem angleCell65 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b65 SixfoldBroadB066.b66 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB012.s65 (by decide +kernel)
private theorem angleCell66 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b66 SixfoldBroadB066.b67 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s66 (by decide +kernel)
private theorem angleCell67 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b67 SixfoldBroadB066.b68 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s67 (by decide +kernel)
private theorem angleCell68 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b68 SixfoldBroadB066.b69 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s68 (by decide +kernel)
private theorem angleCell69 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b69 SixfoldBroadB066.b70 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s69 (by decide +kernel)
private theorem angleCell70 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b70 SixfoldBroadB066.b71 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s70 (by decide +kernel)
private theorem angleCell71 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b71 SixfoldBroadB066.b72 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s71 (by decide +kernel)
private theorem angleCell72 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b72 SixfoldBroadB066.b73 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s72 (by decide +kernel)
private theorem angleCell73 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b73 SixfoldBroadB066.b74 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s73 (by decide +kernel)
private theorem angleCell74 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b74 SixfoldBroadB066.b75 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s74 (by decide +kernel)
private theorem angleCell75 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b75 SixfoldBroadB066.b76 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s75 (by decide +kernel)
private theorem angleCell76 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b76 SixfoldBroadB066.b77 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s76 (by decide +kernel)
private theorem angleCell77 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b77 SixfoldBroadB066.b78 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s77 (by decide +kernel)
private theorem angleCell78 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b78 SixfoldBroadB066.b79 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s78 (by decide +kernel)
private theorem angleCell79 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b79 SixfoldBroadB066.b80 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s79 (by decide +kernel)
private theorem angleCell80 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b80 SixfoldBroadB066.b81 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s80 (by decide +kernel)
private theorem angleCell81 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b81 SixfoldBroadB066.b82 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s81 (by decide +kernel)
private theorem angleCell82 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b82 SixfoldBroadB066.b83 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s82 (by decide +kernel)
private theorem angleCell83 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b83 SixfoldBroadB066.b84 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s83 (by decide +kernel)
private theorem angleCell84 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b84 SixfoldBroadB066.b85 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s84 (by decide +kernel)
private theorem angleCell85 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b85 SixfoldBroadB066.b86 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s85 (by decide +kernel)
private theorem angleCell86 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b86 SixfoldBroadB066.b87 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s86 (by decide +kernel)
private theorem angleCell87 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b87 SixfoldBroadB066.b88 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s87 (by decide +kernel)
private theorem angleCell88 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b88 SixfoldBroadB066.b89 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s88 (by decide +kernel)
private theorem angleCell89 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b89 SixfoldBroadB066.b90 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s89 (by decide +kernel)
private theorem angleCell90 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b90 SixfoldBroadB066.b91 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s90 (by decide +kernel)
private theorem angleCell91 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b91 SixfoldBroadB066.b92 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s91 (by decide +kernel)
private theorem angleCell92 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b92 SixfoldBroadB066.b93 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s92 (by decide +kernel)
private theorem angleCell93 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b93 SixfoldBroadB066.b94 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s93 (by decide +kernel)
private theorem angleCell94 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b94 SixfoldBroadB066.b95 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s94 (by decide +kernel)
private theorem angleCell95 : AngleChain (-7/100) (156/100) SixfoldBroadB066.b95 SixfoldBroadB066.b96 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s95 (by decide +kernel)
private theorem sub40 : AngleChain (-7/100) (156/100) SixfoldBroadB012.b40 SixfoldBroadB066.b96 (mark 96-mark 40) := by
  convert! (((((((((((((((((((((((((((((((((((((((((((((((((((((((angleCell40).join angleCell41).join angleCell42).join angleCell43).join angleCell44).join angleCell45).join angleCell46).join angleCell47).join angleCell48).join angleCell49).join angleCell50).join angleCell51).join angleCell52).join angleCell53).join angleCell54).join angleCell55).join angleCell56).join angleCell57).join angleCell58).join angleCell59).join angleCell60).join angleCell61).join angleCell62).join angleCell63).join angleCell64).join angleCell65).join angleCell66).join angleCell67).join angleCell68).join angleCell69).join angleCell70).join angleCell71).join angleCell72).join angleCell73).join angleCell74).join angleCell75).join angleCell76).join angleCell77).join angleCell78).join angleCell79).join angleCell80).join angleCell81).join angleCell82).join angleCell83).join angleCell84).join angleCell85).join angleCell86).join angleCell87).join angleCell88).join angleCell89).join angleCell90).join angleCell91).join angleCell92).join angleCell93).join angleCell94).join angleCell95 using 1
  norm_num [mark]; ring
theorem node96 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB066.b96 (Flow (mark 96) a) := by
  have r := sub40.endpoint _ (node40 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles40 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 40) (mark 96)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (156/100:ℝ) := by
  have r := angle_after_prefix node40 sub40 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell96 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b96 SixfoldBroadB066.b97 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s96 (by decide +kernel)
private theorem angleCell97 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b97 SixfoldBroadB066.b98 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s97 (by decide +kernel)
private theorem angleCell98 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b98 SixfoldBroadB066.b99 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s98 (by decide +kernel)
private theorem angleCell99 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b99 SixfoldBroadB066.b100 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s99 (by decide +kernel)
private theorem angleCell100 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b100 SixfoldBroadB066.b101 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s100 (by decide +kernel)
private theorem angleCell101 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b101 SixfoldBroadB066.b102 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s101 (by decide +kernel)
private theorem angleCell102 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b102 SixfoldBroadB066.b103 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s102 (by decide +kernel)
private theorem angleCell103 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b103 SixfoldBroadB066.b104 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s103 (by decide +kernel)
private theorem angleCell104 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b104 SixfoldBroadB066.b105 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s104 (by decide +kernel)
private theorem angleCell105 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b105 SixfoldBroadB066.b106 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s105 (by decide +kernel)
private theorem angleCell106 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b106 SixfoldBroadB066.b107 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s106 (by decide +kernel)
private theorem angleCell107 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b107 SixfoldBroadB066.b108 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s107 (by decide +kernel)
private theorem angleCell108 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b108 SixfoldBroadB066.b109 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s108 (by decide +kernel)
private theorem angleCell109 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b109 SixfoldBroadB066.b110 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s109 (by decide +kernel)
private theorem angleCell110 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b110 SixfoldBroadB066.b111 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s110 (by decide +kernel)
private theorem angleCell111 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b111 SixfoldBroadB066.b112 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s111 (by decide +kernel)
private theorem sub96 : AngleChain (-7/100) (208/100) SixfoldBroadB066.b96 SixfoldBroadB066.b112 (mark 112-mark 96) := by
  convert! (((((((((((((((angleCell96).join angleCell97).join angleCell98).join angleCell99).join angleCell100).join angleCell101).join angleCell102).join angleCell103).join angleCell104).join angleCell105).join angleCell106).join angleCell107).join angleCell108).join angleCell109).join angleCell110).join angleCell111 using 1
  norm_num [mark]; ring
theorem node112 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB066.b112 (Flow (mark 112) a) := by
  have r := sub96.endpoint _ (node96 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles96 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 96) (mark 112)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (208/100:ℝ) := by
  have r := angle_after_prefix node96 sub96 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell112 : AngleChain (158/100) (208/100) SixfoldBroadB066.b112 SixfoldBroadB066.b113 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s112 (by decide +kernel)
private theorem angleCell113 : AngleChain (158/100) (208/100) SixfoldBroadB066.b113 SixfoldBroadB066.b114 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s113 (by decide +kernel)
private theorem angleCell114 : AngleChain (158/100) (208/100) SixfoldBroadB066.b114 SixfoldBroadB066.b115 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s114 (by decide +kernel)
private theorem angleCell115 : AngleChain (158/100) (208/100) SixfoldBroadB066.b115 SixfoldBroadB066.b116 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s115 (by decide +kernel)
private theorem angleCell116 : AngleChain (158/100) (208/100) SixfoldBroadB066.b116 SixfoldBroadB066.b117 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s116 (by decide +kernel)
private theorem angleCell117 : AngleChain (158/100) (208/100) SixfoldBroadB066.b117 SixfoldBroadB066.b118 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s117 (by decide +kernel)
private theorem angleCell118 : AngleChain (158/100) (208/100) SixfoldBroadB066.b118 SixfoldBroadB066.b119 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s118 (by decide +kernel)
private theorem angleCell119 : AngleChain (158/100) (208/100) SixfoldBroadB066.b119 SixfoldBroadB120.b120 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB066.s119 (by decide +kernel)
private theorem angleCell120 : AngleChain (158/100) (208/100) SixfoldBroadB120.b120 SixfoldBroadB120.b121 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s120 (by decide +kernel)
private theorem angleCell121 : AngleChain (158/100) (208/100) SixfoldBroadB120.b121 SixfoldBroadB120.b122 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s121 (by decide +kernel)
private theorem angleCell122 : AngleChain (158/100) (208/100) SixfoldBroadB120.b122 SixfoldBroadB120.b123 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s122 (by decide +kernel)
private theorem angleCell123 : AngleChain (158/100) (208/100) SixfoldBroadB120.b123 SixfoldBroadB120.b124 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s123 (by decide +kernel)
private theorem angleCell124 : AngleChain (158/100) (208/100) SixfoldBroadB120.b124 SixfoldBroadB120.b125 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s124 (by decide +kernel)
private theorem angleCell125 : AngleChain (158/100) (208/100) SixfoldBroadB120.b125 SixfoldBroadB120.b126 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s125 (by decide +kernel)
private theorem angleCell126 : AngleChain (158/100) (208/100) SixfoldBroadB120.b126 SixfoldBroadB120.b127 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s126 (by decide +kernel)
private theorem angleCell127 : AngleChain (158/100) (208/100) SixfoldBroadB120.b127 SixfoldBroadB120.b128 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s127 (by decide +kernel)
private theorem angleCell128 : AngleChain (158/100) (208/100) SixfoldBroadB120.b128 SixfoldBroadB120.b129 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s128 (by decide +kernel)
private theorem angleCell129 : AngleChain (158/100) (208/100) SixfoldBroadB120.b129 SixfoldBroadB120.b130 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s129 (by decide +kernel)
private theorem angleCell130 : AngleChain (158/100) (208/100) SixfoldBroadB120.b130 SixfoldBroadB120.b131 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s130 (by decide +kernel)
private theorem angleCell131 : AngleChain (158/100) (208/100) SixfoldBroadB120.b131 SixfoldBroadB120.b132 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s131 (by decide +kernel)
private theorem angleCell132 : AngleChain (158/100) (208/100) SixfoldBroadB120.b132 SixfoldBroadB120.b133 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s132 (by decide +kernel)
private theorem angleCell133 : AngleChain (158/100) (208/100) SixfoldBroadB120.b133 SixfoldBroadB120.b134 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s133 (by decide +kernel)
private theorem angleCell134 : AngleChain (158/100) (208/100) SixfoldBroadB120.b134 SixfoldBroadB120.b135 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s134 (by decide +kernel)
private theorem angleCell135 : AngleChain (158/100) (208/100) SixfoldBroadB120.b135 SixfoldBroadB120.b136 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s135 (by decide +kernel)
private theorem angleCell136 : AngleChain (158/100) (208/100) SixfoldBroadB120.b136 SixfoldBroadB120.b137 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s136 (by decide +kernel)
private theorem angleCell137 : AngleChain (158/100) (208/100) SixfoldBroadB120.b137 SixfoldBroadB120.b138 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s137 (by decide +kernel)
private theorem angleCell138 : AngleChain (158/100) (208/100) SixfoldBroadB120.b138 SixfoldBroadB120.b139 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s138 (by decide +kernel)
private theorem angleCell139 : AngleChain (158/100) (208/100) SixfoldBroadB120.b139 SixfoldBroadB120.b140 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s139 (by decide +kernel)
private theorem angleCell140 : AngleChain (158/100) (208/100) SixfoldBroadB120.b140 SixfoldBroadB120.b141 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s140 (by decide +kernel)
private theorem angleCell141 : AngleChain (158/100) (208/100) SixfoldBroadB120.b141 SixfoldBroadB120.b142 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s141 (by decide +kernel)
private theorem angleCell142 : AngleChain (158/100) (208/100) SixfoldBroadB120.b142 SixfoldBroadB120.b143 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s142 (by decide +kernel)
private theorem angleCell143 : AngleChain (158/100) (208/100) SixfoldBroadB120.b143 SixfoldBroadB120.b144 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s143 (by decide +kernel)
private theorem angleCell144 : AngleChain (158/100) (208/100) SixfoldBroadB120.b144 SixfoldBroadB120.b145 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s144 (by decide +kernel)
private theorem angleCell145 : AngleChain (158/100) (208/100) SixfoldBroadB120.b145 SixfoldBroadB120.b146 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s145 (by decide +kernel)
private theorem angleCell146 : AngleChain (158/100) (208/100) SixfoldBroadB120.b146 SixfoldBroadB120.b147 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s146 (by decide +kernel)
private theorem angleCell147 : AngleChain (158/100) (208/100) SixfoldBroadB120.b147 SixfoldBroadB120.b148 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s147 (by decide +kernel)
private theorem angleCell148 : AngleChain (158/100) (208/100) SixfoldBroadB120.b148 SixfoldBroadB120.b149 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s148 (by decide +kernel)
private theorem angleCell149 : AngleChain (158/100) (208/100) SixfoldBroadB120.b149 SixfoldBroadB120.b150 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s149 (by decide +kernel)
private theorem angleCell150 : AngleChain (158/100) (208/100) SixfoldBroadB120.b150 SixfoldBroadB120.b151 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s150 (by decide +kernel)
private theorem angleCell151 : AngleChain (158/100) (208/100) SixfoldBroadB120.b151 SixfoldBroadB120.b152 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s151 (by decide +kernel)
private theorem angleCell152 : AngleChain (158/100) (208/100) SixfoldBroadB120.b152 SixfoldBroadB120.b153 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s152 (by decide +kernel)
private theorem angleCell153 : AngleChain (158/100) (208/100) SixfoldBroadB120.b153 SixfoldBroadB120.b154 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s153 (by decide +kernel)
private theorem angleCell154 : AngleChain (158/100) (208/100) SixfoldBroadB120.b154 SixfoldBroadB120.b155 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s154 (by decide +kernel)
private theorem angleCell155 : AngleChain (158/100) (208/100) SixfoldBroadB120.b155 SixfoldBroadB120.b156 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s155 (by decide +kernel)
private theorem angleCell156 : AngleChain (158/100) (208/100) SixfoldBroadB120.b156 SixfoldBroadB120.b157 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s156 (by decide +kernel)
private theorem angleCell157 : AngleChain (158/100) (208/100) SixfoldBroadB120.b157 SixfoldBroadB120.b158 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s157 (by decide +kernel)
private theorem angleCell158 : AngleChain (158/100) (208/100) SixfoldBroadB120.b158 SixfoldBroadB120.b159 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s158 (by decide +kernel)
private theorem angleCell159 : AngleChain (158/100) (208/100) SixfoldBroadB120.b159 SixfoldBroadB120.b160 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s159 (by decide +kernel)
private theorem angleCell160 : AngleChain (158/100) (208/100) SixfoldBroadB120.b160 SixfoldBroadB120.b161 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s160 (by decide +kernel)
private theorem angleCell161 : AngleChain (158/100) (208/100) SixfoldBroadB120.b161 SixfoldBroadB120.b162 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s161 (by decide +kernel)
private theorem angleCell162 : AngleChain (158/100) (208/100) SixfoldBroadB120.b162 SixfoldBroadB120.b163 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s162 (by decide +kernel)
private theorem angleCell163 : AngleChain (158/100) (208/100) SixfoldBroadB120.b163 SixfoldBroadB120.b164 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s163 (by decide +kernel)
private theorem angleCell164 : AngleChain (158/100) (208/100) SixfoldBroadB120.b164 SixfoldBroadB120.b165 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s164 (by decide +kernel)
private theorem angleCell165 : AngleChain (158/100) (208/100) SixfoldBroadB120.b165 SixfoldBroadB120.b166 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s165 (by decide +kernel)
private theorem angleCell166 : AngleChain (158/100) (208/100) SixfoldBroadB120.b166 SixfoldBroadB120.b167 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s166 (by decide +kernel)
private theorem angleCell167 : AngleChain (158/100) (208/100) SixfoldBroadB120.b167 SixfoldBroadB120.b168 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s167 (by decide +kernel)
private theorem angleCell168 : AngleChain (158/100) (208/100) SixfoldBroadB120.b168 SixfoldBroadB120.b169 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s168 (by decide +kernel)
private theorem angleCell169 : AngleChain (158/100) (208/100) SixfoldBroadB120.b169 SixfoldBroadB120.b170 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s169 (by decide +kernel)
private theorem angleCell170 : AngleChain (158/100) (208/100) SixfoldBroadB120.b170 SixfoldBroadB120.b171 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s170 (by decide +kernel)
private theorem angleCell171 : AngleChain (158/100) (208/100) SixfoldBroadB120.b171 SixfoldBroadB120.b172 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s171 (by decide +kernel)
private theorem angleCell172 : AngleChain (158/100) (208/100) SixfoldBroadB120.b172 SixfoldBroadB120.b173 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s172 (by decide +kernel)
private theorem angleCell173 : AngleChain (158/100) (208/100) SixfoldBroadB120.b173 SixfoldBroadB174.b174 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB120.s173 (by decide +kernel)
private theorem angleCell174 : AngleChain (158/100) (208/100) SixfoldBroadB174.b174 SixfoldBroadB174.b175 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s174 (by decide +kernel)
private theorem angleCell175 : AngleChain (158/100) (208/100) SixfoldBroadB174.b175 SixfoldBroadB174.b176 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s175 (by decide +kernel)
private theorem angleCell176 : AngleChain (158/100) (208/100) SixfoldBroadB174.b176 SixfoldBroadB174.b177 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s176 (by decide +kernel)
private theorem angleCell177 : AngleChain (158/100) (208/100) SixfoldBroadB174.b177 SixfoldBroadB174.b178 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s177 (by decide +kernel)
private theorem angleCell178 : AngleChain (158/100) (208/100) SixfoldBroadB174.b178 SixfoldBroadB174.b179 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s178 (by decide +kernel)
private theorem angleCell179 : AngleChain (158/100) (208/100) SixfoldBroadB174.b179 SixfoldBroadB174.b180 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s179 (by decide +kernel)
private theorem angleCell180 : AngleChain (158/100) (208/100) SixfoldBroadB174.b180 SixfoldBroadB174.b181 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s180 (by decide +kernel)
private theorem angleCell181 : AngleChain (158/100) (208/100) SixfoldBroadB174.b181 SixfoldBroadB174.b182 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s181 (by decide +kernel)
private theorem angleCell182 : AngleChain (158/100) (208/100) SixfoldBroadB174.b182 SixfoldBroadB174.b183 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s182 (by decide +kernel)
private theorem angleCell183 : AngleChain (158/100) (208/100) SixfoldBroadB174.b183 SixfoldBroadB174.b184 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s183 (by decide +kernel)
private theorem angleCell184 : AngleChain (158/100) (208/100) SixfoldBroadB174.b184 SixfoldBroadB174.b185 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s184 (by decide +kernel)
private theorem angleCell185 : AngleChain (158/100) (208/100) SixfoldBroadB174.b185 SixfoldBroadB174.b186 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s185 (by decide +kernel)
private theorem angleCell186 : AngleChain (158/100) (208/100) SixfoldBroadB174.b186 SixfoldBroadB174.b187 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s186 (by decide +kernel)
private theorem angleCell187 : AngleChain (158/100) (208/100) SixfoldBroadB174.b187 SixfoldBroadB174.b188 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s187 (by decide +kernel)
private theorem angleCell188 : AngleChain (158/100) (208/100) SixfoldBroadB174.b188 SixfoldBroadB174.b189 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s188 (by decide +kernel)
private theorem angleCell189 : AngleChain (158/100) (208/100) SixfoldBroadB174.b189 SixfoldBroadB174.b190 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s189 (by decide +kernel)
private theorem angleCell190 : AngleChain (158/100) (208/100) SixfoldBroadB174.b190 SixfoldBroadB174.b191 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s190 (by decide +kernel)
private theorem angleCell191 : AngleChain (158/100) (208/100) SixfoldBroadB174.b191 SixfoldBroadB174.b192 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s191 (by decide +kernel)
private theorem angleCell192 : AngleChain (158/100) (208/100) SixfoldBroadB174.b192 SixfoldBroadB174.b193 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s192 (by decide +kernel)
private theorem angleCell193 : AngleChain (158/100) (208/100) SixfoldBroadB174.b193 SixfoldBroadB174.b194 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s193 (by decide +kernel)
private theorem angleCell194 : AngleChain (158/100) (208/100) SixfoldBroadB174.b194 SixfoldBroadB174.b195 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s194 (by decide +kernel)
private theorem angleCell195 : AngleChain (158/100) (208/100) SixfoldBroadB174.b195 SixfoldBroadB174.b196 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s195 (by decide +kernel)
private theorem angleCell196 : AngleChain (158/100) (208/100) SixfoldBroadB174.b196 SixfoldBroadB174.b197 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s196 (by decide +kernel)
private theorem angleCell197 : AngleChain (158/100) (208/100) SixfoldBroadB174.b197 SixfoldBroadB174.b198 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s197 (by decide +kernel)
private theorem angleCell198 : AngleChain (158/100) (208/100) SixfoldBroadB174.b198 SixfoldBroadB174.b199 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s198 (by decide +kernel)
private theorem angleCell199 : AngleChain (158/100) (208/100) SixfoldBroadB174.b199 SixfoldBroadB174.b200 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s199 (by decide +kernel)
private theorem angleCell200 : AngleChain (158/100) (208/100) SixfoldBroadB174.b200 SixfoldBroadB174.b201 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s200 (by decide +kernel)
private theorem angleCell201 : AngleChain (158/100) (208/100) SixfoldBroadB174.b201 SixfoldBroadB174.b202 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s201 (by decide +kernel)
private theorem angleCell202 : AngleChain (158/100) (208/100) SixfoldBroadB174.b202 SixfoldBroadB174.b203 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s202 (by decide +kernel)
private theorem angleCell203 : AngleChain (158/100) (208/100) SixfoldBroadB174.b203 SixfoldBroadB174.b204 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s203 (by decide +kernel)
private theorem angleCell204 : AngleChain (158/100) (208/100) SixfoldBroadB174.b204 SixfoldBroadB174.b205 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s204 (by decide +kernel)
private theorem angleCell205 : AngleChain (158/100) (208/100) SixfoldBroadB174.b205 SixfoldBroadB174.b206 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s205 (by decide +kernel)
private theorem angleCell206 : AngleChain (158/100) (208/100) SixfoldBroadB174.b206 SixfoldBroadB174.b207 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s206 (by decide +kernel)
private theorem angleCell207 : AngleChain (158/100) (208/100) SixfoldBroadB174.b207 SixfoldBroadB174.b208 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s207 (by decide +kernel)
private theorem angleCell208 : AngleChain (158/100) (208/100) SixfoldBroadB174.b208 SixfoldBroadB174.b209 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s208 (by decide +kernel)
private theorem angleCell209 : AngleChain (158/100) (208/100) SixfoldBroadB174.b209 SixfoldBroadB174.b210 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s209 (by decide +kernel)
private theorem angleCell210 : AngleChain (158/100) (208/100) SixfoldBroadB174.b210 SixfoldBroadB174.b211 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s210 (by decide +kernel)
private theorem angleCell211 : AngleChain (158/100) (208/100) SixfoldBroadB174.b211 SixfoldBroadB174.b212 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s211 (by decide +kernel)
private theorem angleCell212 : AngleChain (158/100) (208/100) SixfoldBroadB174.b212 SixfoldBroadB174.b213 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s212 (by decide +kernel)
private theorem angleCell213 : AngleChain (158/100) (208/100) SixfoldBroadB174.b213 SixfoldBroadB174.b214 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s213 (by decide +kernel)
private theorem angleCell214 : AngleChain (158/100) (208/100) SixfoldBroadB174.b214 SixfoldBroadB174.b215 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s214 (by decide +kernel)
private theorem angleCell215 : AngleChain (158/100) (208/100) SixfoldBroadB174.b215 SixfoldBroadB174.b216 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s215 (by decide +kernel)
private theorem angleCell216 : AngleChain (158/100) (208/100) SixfoldBroadB174.b216 SixfoldBroadB174.b217 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s216 (by decide +kernel)
private theorem angleCell217 : AngleChain (158/100) (208/100) SixfoldBroadB174.b217 SixfoldBroadB174.b218 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s217 (by decide +kernel)
private theorem angleCell218 : AngleChain (158/100) (208/100) SixfoldBroadB174.b218 SixfoldBroadB174.b219 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s218 (by decide +kernel)
private theorem angleCell219 : AngleChain (158/100) (208/100) SixfoldBroadB174.b219 SixfoldBroadB174.b220 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s219 (by decide +kernel)
private theorem angleCell220 : AngleChain (158/100) (208/100) SixfoldBroadB174.b220 SixfoldBroadB174.b221 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s220 (by decide +kernel)
private theorem angleCell221 : AngleChain (158/100) (208/100) SixfoldBroadB174.b221 SixfoldBroadB174.b222 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s221 (by decide +kernel)
private theorem angleCell222 : AngleChain (158/100) (208/100) SixfoldBroadB174.b222 SixfoldBroadB174.b223 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s222 (by decide +kernel)
private theorem angleCell223 : AngleChain (158/100) (208/100) SixfoldBroadB174.b223 SixfoldBroadB174.b224 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s223 (by decide +kernel)
private theorem angleCell224 : AngleChain (158/100) (208/100) SixfoldBroadB174.b224 SixfoldBroadB174.b225 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s224 (by decide +kernel)
private theorem angleCell225 : AngleChain (158/100) (208/100) SixfoldBroadB174.b225 SixfoldBroadB174.b226 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s225 (by decide +kernel)
private theorem angleCell226 : AngleChain (158/100) (208/100) SixfoldBroadB174.b226 SixfoldBroadB174.b227 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s226 (by decide +kernel)
private theorem angleCell227 : AngleChain (158/100) (208/100) SixfoldBroadB174.b227 SixfoldBroadB228.b228 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB174.s227 (by decide +kernel)
private theorem angleCell228 : AngleChain (158/100) (208/100) SixfoldBroadB228.b228 SixfoldBroadB228.b229 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s228 (by decide +kernel)
private theorem angleCell229 : AngleChain (158/100) (208/100) SixfoldBroadB228.b229 SixfoldBroadB228.b230 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s229 (by decide +kernel)
private theorem angleCell230 : AngleChain (158/100) (208/100) SixfoldBroadB228.b230 SixfoldBroadB228.b231 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s230 (by decide +kernel)
private theorem angleCell231 : AngleChain (158/100) (208/100) SixfoldBroadB228.b231 SixfoldBroadB228.b232 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s231 (by decide +kernel)
private theorem angleCell232 : AngleChain (158/100) (208/100) SixfoldBroadB228.b232 SixfoldBroadB228.b233 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s232 (by decide +kernel)
private theorem angleCell233 : AngleChain (158/100) (208/100) SixfoldBroadB228.b233 SixfoldBroadB228.b234 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s233 (by decide +kernel)
private theorem angleCell234 : AngleChain (158/100) (208/100) SixfoldBroadB228.b234 SixfoldBroadB228.b235 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s234 (by decide +kernel)
private theorem angleCell235 : AngleChain (158/100) (208/100) SixfoldBroadB228.b235 SixfoldBroadB228.b236 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s235 (by decide +kernel)
private theorem angleCell236 : AngleChain (158/100) (208/100) SixfoldBroadB228.b236 SixfoldBroadB228.b237 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s236 (by decide +kernel)
private theorem angleCell237 : AngleChain (158/100) (208/100) SixfoldBroadB228.b237 SixfoldBroadB228.b238 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s237 (by decide +kernel)
private theorem angleCell238 : AngleChain (158/100) (208/100) SixfoldBroadB228.b238 SixfoldBroadB228.b239 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s238 (by decide +kernel)
private theorem angleCell239 : AngleChain (158/100) (208/100) SixfoldBroadB228.b239 SixfoldBroadB228.b240 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s239 (by decide +kernel)
private theorem angleCell240 : AngleChain (158/100) (208/100) SixfoldBroadB228.b240 SixfoldBroadB228.b241 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s240 (by decide +kernel)
private theorem angleCell241 : AngleChain (158/100) (208/100) SixfoldBroadB228.b241 SixfoldBroadB228.b242 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s241 (by decide +kernel)
private theorem angleCell242 : AngleChain (158/100) (208/100) SixfoldBroadB228.b242 SixfoldBroadB228.b243 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s242 (by decide +kernel)
private theorem angleCell243 : AngleChain (158/100) (208/100) SixfoldBroadB228.b243 SixfoldBroadB228.b244 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s243 (by decide +kernel)
private theorem angleCell244 : AngleChain (158/100) (208/100) SixfoldBroadB228.b244 SixfoldBroadB228.b245 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s244 (by decide +kernel)
private theorem angleCell245 : AngleChain (158/100) (208/100) SixfoldBroadB228.b245 SixfoldBroadB228.b246 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s245 (by decide +kernel)
private theorem angleCell246 : AngleChain (158/100) (208/100) SixfoldBroadB228.b246 SixfoldBroadB228.b247 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s246 (by decide +kernel)
private theorem angleCell247 : AngleChain (158/100) (208/100) SixfoldBroadB228.b247 SixfoldBroadB228.b248 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s247 (by decide +kernel)
private theorem angleCell248 : AngleChain (158/100) (208/100) SixfoldBroadB228.b248 SixfoldBroadB228.b249 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s248 (by decide +kernel)
private theorem angleCell249 : AngleChain (158/100) (208/100) SixfoldBroadB228.b249 SixfoldBroadB228.b250 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s249 (by decide +kernel)
private theorem angleCell250 : AngleChain (158/100) (208/100) SixfoldBroadB228.b250 SixfoldBroadB228.b251 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s250 (by decide +kernel)
private theorem angleCell251 : AngleChain (158/100) (208/100) SixfoldBroadB228.b251 SixfoldBroadB228.b252 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s251 (by decide +kernel)
private theorem angleCell252 : AngleChain (158/100) (208/100) SixfoldBroadB228.b252 SixfoldBroadB228.b253 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s252 (by decide +kernel)
private theorem angleCell253 : AngleChain (158/100) (208/100) SixfoldBroadB228.b253 SixfoldBroadB228.b254 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s253 (by decide +kernel)
private theorem angleCell254 : AngleChain (158/100) (208/100) SixfoldBroadB228.b254 SixfoldBroadB228.b255 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s254 (by decide +kernel)
private theorem angleCell255 : AngleChain (158/100) (208/100) SixfoldBroadB228.b255 SixfoldBroadB228.b256 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s255 (by decide +kernel)
private theorem sub112 : AngleChain (158/100) (208/100) SixfoldBroadB066.b112 SixfoldBroadB228.b256 (mark 256-mark 112) := by
  convert! (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((angleCell112).join angleCell113).join angleCell114).join angleCell115).join angleCell116).join angleCell117).join angleCell118).join angleCell119).join angleCell120).join angleCell121).join angleCell122).join angleCell123).join angleCell124).join angleCell125).join angleCell126).join angleCell127).join angleCell128).join angleCell129).join angleCell130).join angleCell131).join angleCell132).join angleCell133).join angleCell134).join angleCell135).join angleCell136).join angleCell137).join angleCell138).join angleCell139).join angleCell140).join angleCell141).join angleCell142).join angleCell143).join angleCell144).join angleCell145).join angleCell146).join angleCell147).join angleCell148).join angleCell149).join angleCell150).join angleCell151).join angleCell152).join angleCell153).join angleCell154).join angleCell155).join angleCell156).join angleCell157).join angleCell158).join angleCell159).join angleCell160).join angleCell161).join angleCell162).join angleCell163).join angleCell164).join angleCell165).join angleCell166).join angleCell167).join angleCell168).join angleCell169).join angleCell170).join angleCell171).join angleCell172).join angleCell173).join angleCell174).join angleCell175).join angleCell176).join angleCell177).join angleCell178).join angleCell179).join angleCell180).join angleCell181).join angleCell182).join angleCell183).join angleCell184).join angleCell185).join angleCell186).join angleCell187).join angleCell188).join angleCell189).join angleCell190).join angleCell191).join angleCell192).join angleCell193).join angleCell194).join angleCell195).join angleCell196).join angleCell197).join angleCell198).join angleCell199).join angleCell200).join angleCell201).join angleCell202).join angleCell203).join angleCell204).join angleCell205).join angleCell206).join angleCell207).join angleCell208).join angleCell209).join angleCell210).join angleCell211).join angleCell212).join angleCell213).join angleCell214).join angleCell215).join angleCell216).join angleCell217).join angleCell218).join angleCell219).join angleCell220).join angleCell221).join angleCell222).join angleCell223).join angleCell224).join angleCell225).join angleCell226).join angleCell227).join angleCell228).join angleCell229).join angleCell230).join angleCell231).join angleCell232).join angleCell233).join angleCell234).join angleCell235).join angleCell236).join angleCell237).join angleCell238).join angleCell239).join angleCell240).join angleCell241).join angleCell242).join angleCell243).join angleCell244).join angleCell245).join angleCell246).join angleCell247).join angleCell248).join angleCell249).join angleCell250).join angleCell251).join angleCell252).join angleCell253).join angleCell254).join angleCell255 using 1
  norm_num [mark]; ring
theorem node256 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB228.b256 (Flow (mark 256) a) := by
  have r := sub112.endpoint _ (node112 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles112 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 112) (mark 256)) :
    rotatingAngle (seed u) x∈Icc (158/100:ℝ) (208/100:ℝ) := by
  have r := angle_after_prefix node112 sub112 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell256 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b256 SixfoldBroadB228.b257 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s256 (by decide +kernel)
private theorem angleCell257 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b257 SixfoldBroadB228.b258 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s257 (by decide +kernel)
private theorem angleCell258 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b258 SixfoldBroadB228.b259 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s258 (by decide +kernel)
private theorem angleCell259 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b259 SixfoldBroadB228.b260 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s259 (by decide +kernel)
private theorem angleCell260 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b260 SixfoldBroadB228.b261 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s260 (by decide +kernel)
private theorem angleCell261 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b261 SixfoldBroadB228.b262 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s261 (by decide +kernel)
private theorem angleCell262 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b262 SixfoldBroadB228.b263 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s262 (by decide +kernel)
private theorem angleCell263 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b263 SixfoldBroadB228.b264 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s263 (by decide +kernel)
private theorem sub256 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b256 SixfoldBroadB228.b264 (mark 264-mark 256) := by
  convert! (((((((angleCell256).join angleCell257).join angleCell258).join angleCell259).join angleCell260).join angleCell261).join angleCell262).join angleCell263 using 1
  norm_num [mark]; ring
theorem node264 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB228.b264 (Flow (mark 264) a) := by
  have r := sub256.endpoint _ (node256 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles256 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 256) (mark 264)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (208/100:ℝ) := by
  have r := angle_after_prefix node256 sub256 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell264 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b264 SixfoldBroadB228.b265 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s264 (by decide +kernel)
private theorem angleCell265 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b265 SixfoldBroadB228.b266 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s265 (by decide +kernel)
private theorem angleCell266 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b266 SixfoldBroadB228.b267 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s266 (by decide +kernel)
private theorem angleCell267 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b267 SixfoldBroadB228.b268 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s267 (by decide +kernel)
private theorem angleCell268 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b268 SixfoldBroadB228.b269 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s268 (by decide +kernel)
private theorem angleCell269 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b269 SixfoldBroadB228.b270 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s269 (by decide +kernel)
private theorem angleCell270 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b270 SixfoldBroadB228.b271 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s270 (by decide +kernel)
private theorem angleCell271 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b271 SixfoldBroadB228.b272 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s271 (by decide +kernel)
private theorem sub264 : AngleChain (-7/100) (208/100) SixfoldBroadB228.b264 SixfoldBroadB228.b272 (mark 272-mark 264) := by
  convert! (((((((angleCell264).join angleCell265).join angleCell266).join angleCell267).join angleCell268).join angleCell269).join angleCell270).join angleCell271 using 1
  norm_num [mark]; ring
theorem node272 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB228.b272 (Flow (mark 272) a) := by
  have r := sub264.endpoint _ (node264 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles264 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 264) (mark 272)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (208/100:ℝ) := by
  have r := angle_after_prefix node264 sub264 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
private theorem angleCell272 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b272 SixfoldBroadB228.b273 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s272 (by decide +kernel)
private theorem angleCell273 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b273 SixfoldBroadB228.b274 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s273 (by decide +kernel)
private theorem angleCell274 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b274 SixfoldBroadB228.b275 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s274 (by decide +kernel)
private theorem angleCell275 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b275 SixfoldBroadB228.b276 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s275 (by decide +kernel)
private theorem angleCell276 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b276 SixfoldBroadB228.b277 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s276 (by decide +kernel)
private theorem angleCell277 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b277 SixfoldBroadB228.b278 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s277 (by decide +kernel)
private theorem angleCell278 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b278 SixfoldBroadB228.b279 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s278 (by decide +kernel)
private theorem angleCell279 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b279 SixfoldBroadB228.b280 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s279 (by decide +kernel)
private theorem angleCell280 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b280 SixfoldBroadB228.b281 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s280 (by decide +kernel)
private theorem angleCell281 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b281 SixfoldBroadB282.b282 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB228.s281 (by decide +kernel)
private theorem angleCell282 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b282 SixfoldBroadB282.b283 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s282 (by decide +kernel)
private theorem angleCell283 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b283 SixfoldBroadB282.b284 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s283 (by decide +kernel)
private theorem angleCell284 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b284 SixfoldBroadB282.b285 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s284 (by decide +kernel)
private theorem angleCell285 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b285 SixfoldBroadB282.b286 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s285 (by decide +kernel)
private theorem angleCell286 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b286 SixfoldBroadB282.b287 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s286 (by decide +kernel)
private theorem angleCell287 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b287 SixfoldBroadB282.b288 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s287 (by decide +kernel)
private theorem angleCell288 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b288 SixfoldBroadB282.b289 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s288 (by decide +kernel)
private theorem angleCell289 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b289 SixfoldBroadB282.b290 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s289 (by decide +kernel)
private theorem angleCell290 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b290 SixfoldBroadB282.b291 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s290 (by decide +kernel)
private theorem angleCell291 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b291 SixfoldBroadB282.b292 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s291 (by decide +kernel)
private theorem angleCell292 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b292 SixfoldBroadB282.b293 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s292 (by decide +kernel)
private theorem angleCell293 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b293 SixfoldBroadB282.b294 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s293 (by decide +kernel)
private theorem angleCell294 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b294 SixfoldBroadB282.b295 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s294 (by decide +kernel)
private theorem angleCell295 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b295 SixfoldBroadB282.b296 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s295 (by decide +kernel)
private theorem angleCell296 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b296 SixfoldBroadB282.b297 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s296 (by decide +kernel)
private theorem angleCell297 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b297 SixfoldBroadB282.b298 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s297 (by decide +kernel)
private theorem angleCell298 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b298 SixfoldBroadB282.b299 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s298 (by decide +kernel)
private theorem angleCell299 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b299 SixfoldBroadB282.b300 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s299 (by decide +kernel)
private theorem angleCell300 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b300 SixfoldBroadB282.b301 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s300 (by decide +kernel)
private theorem angleCell301 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b301 SixfoldBroadB282.b302 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s301 (by decide +kernel)
private theorem angleCell302 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b302 SixfoldBroadB282.b303 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s302 (by decide +kernel)
private theorem angleCell303 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b303 SixfoldBroadB282.b304 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s303 (by decide +kernel)
private theorem angleCell304 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b304 SixfoldBroadB282.b305 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s304 (by decide +kernel)
private theorem angleCell305 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b305 SixfoldBroadB282.b306 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s305 (by decide +kernel)
private theorem angleCell306 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b306 SixfoldBroadB282.b307 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s306 (by decide +kernel)
private theorem angleCell307 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b307 SixfoldBroadB282.b308 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s307 (by decide +kernel)
private theorem angleCell308 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b308 SixfoldBroadB282.b309 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s308 (by decide +kernel)
private theorem angleCell309 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b309 SixfoldBroadB282.b310 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s309 (by decide +kernel)
private theorem angleCell310 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b310 SixfoldBroadB282.b311 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s310 (by decide +kernel)
private theorem angleCell311 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b311 SixfoldBroadB282.b312 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s311 (by decide +kernel)
private theorem angleCell312 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b312 SixfoldBroadB282.b313 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s312 (by decide +kernel)
private theorem angleCell313 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b313 SixfoldBroadB282.b314 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s313 (by decide +kernel)
private theorem angleCell314 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b314 SixfoldBroadB282.b315 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s314 (by decide +kernel)
private theorem angleCell315 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b315 SixfoldBroadB282.b316 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s315 (by decide +kernel)
private theorem angleCell316 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b316 SixfoldBroadB282.b317 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s316 (by decide +kernel)
private theorem angleCell317 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b317 SixfoldBroadB282.b318 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s317 (by decide +kernel)
private theorem angleCell318 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b318 SixfoldBroadB282.b319 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s318 (by decide +kernel)
private theorem angleCell319 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b319 SixfoldBroadB282.b320 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s319 (by decide +kernel)
private theorem angleCell320 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b320 SixfoldBroadB282.b321 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s320 (by decide +kernel)
private theorem angleCell321 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b321 SixfoldBroadB282.b322 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s321 (by decide +kernel)
private theorem angleCell322 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b322 SixfoldBroadB282.b323 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s322 (by decide +kernel)
private theorem angleCell323 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b323 SixfoldBroadB282.b324 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s323 (by decide +kernel)
private theorem angleCell324 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b324 SixfoldBroadB282.b325 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s324 (by decide +kernel)
private theorem angleCell325 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b325 SixfoldBroadB282.b326 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s325 (by decide +kernel)
private theorem angleCell326 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b326 SixfoldBroadB282.b327 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s326 (by decide +kernel)
private theorem angleCell327 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b327 SixfoldBroadB282.b328 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s327 (by decide +kernel)
private theorem angleCell328 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b328 SixfoldBroadB282.b329 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s328 (by decide +kernel)
private theorem angleCell329 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b329 SixfoldBroadB282.b330 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s329 (by decide +kernel)
private theorem angleCell330 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b330 SixfoldBroadB282.b331 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s330 (by decide +kernel)
private theorem angleCell331 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b331 SixfoldBroadB282.b332 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s331 (by decide +kernel)
private theorem angleCell332 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b332 SixfoldBroadB282.b333 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s332 (by decide +kernel)
private theorem angleCell333 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b333 SixfoldBroadB282.b334 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s333 (by decide +kernel)
private theorem angleCell334 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b334 SixfoldBroadB282.b335 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s334 (by decide +kernel)
private theorem angleCell335 : AngleChain (-7/100) (156/100) SixfoldBroadB282.b335 SixfoldBroadB282.b336 (broadStep:ℝ) :=
  AngleChain.single SixfoldBroadB282.s335 (by decide +kernel)
private theorem sub272 : AngleChain (-7/100) (156/100) SixfoldBroadB228.b272 SixfoldBroadB282.b336 (mark 336-mark 272) := by
  convert! (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((angleCell272).join angleCell273).join angleCell274).join angleCell275).join angleCell276).join angleCell277).join angleCell278).join angleCell279).join angleCell280).join angleCell281).join angleCell282).join angleCell283).join angleCell284).join angleCell285).join angleCell286).join angleCell287).join angleCell288).join angleCell289).join angleCell290).join angleCell291).join angleCell292).join angleCell293).join angleCell294).join angleCell295).join angleCell296).join angleCell297).join angleCell298).join angleCell299).join angleCell300).join angleCell301).join angleCell302).join angleCell303).join angleCell304).join angleCell305).join angleCell306).join angleCell307).join angleCell308).join angleCell309).join angleCell310).join angleCell311).join angleCell312).join angleCell313).join angleCell314).join angleCell315).join angleCell316).join angleCell317).join angleCell318).join angleCell319).join angleCell320).join angleCell321).join angleCell322).join angleCell323).join angleCell324).join angleCell325).join angleCell326).join angleCell327).join angleCell328).join angleCell329).join angleCell330).join angleCell331).join angleCell332).join angleCell333).join angleCell334).join angleCell335 using 1
  norm_num [mark]; ring
theorem node336 (a : State) (ha : BoxContains broadStart a) : BoxContains SixfoldBroadB282.b336 (Flow (mark 336) a) := by
  have r := sub272.endpoint _ (node272 a ha)
  simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using r
theorem angles272 {u : Triple} (hu : u∈box) {x : ℝ} (hx : x∈Icc (mark 272) (mark 336)) :
    rotatingAngle (seed u) x∈Icc (-7/100:ℝ) (156/100:ℝ) := by
  have r := angle_after_prefix node272 sub272 hu (x:=x) ⟨hx.1,by linarith [hx.2]⟩
  norm_num at r ⊢;exact r
#print axioms angles272
#print axioms node264
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
