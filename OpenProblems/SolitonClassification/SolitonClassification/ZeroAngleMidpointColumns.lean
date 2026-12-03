import SolitonClassification.ZeroAngleActualReturns
noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant Sixfold.Tape
open Sixfold (basis)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option backward.isDefEq.respectTransparency false

private theorem first256 : Joint wideTick wide0 ZeroWide256.b256 d0 ZeroWide256.d256 k0 ZeroWide256.k256
    (256*(wideTick:ℝ)) := by
  convert! (((((((ZeroWide000.block).join ZeroWide032.block).join ZeroWide064.block).join ZeroWide096.block).join ZeroWide128.block).join ZeroWide160.block).join ZeroWide192.block).join ZeroWide224.block using 1
  ring

private theorem next21 : Joint wideTick ZeroWide256.b256 ZeroWide256.b277 ZeroWide256.d256 ZeroWide256.d277
    ZeroWide256.k256 ZeroWide256.k277 (21*(wideTick:ℝ)) := by
  convert! ((((((((((((((((((((ZeroWide256.cell256).join ZeroWide256.cell257).join ZeroWide256.cell258).join ZeroWide256.cell259).join ZeroWide256.cell260).join ZeroWide256.cell261).join ZeroWide256.cell262).join ZeroWide256.cell263).join ZeroWide256.cell264).join ZeroWide256.cell265).join ZeroWide256.cell266).join ZeroWide256.cell267).join ZeroWide256.cell268).join ZeroWide256.cell269).join ZeroWide256.cell270).join ZeroWide256.cell271).join ZeroWide256.cell272).join ZeroWide256.cell273).join ZeroWide256.cell274).join ZeroWide256.cell275).join ZeroWide256.cell276 using 1
  ring

private theorem first277 : Joint wideTick wide0 ZeroWide256.b277 d0 ZeroWide256.d277 k0 ZeroWide256.k277
    (277*(wideTick:ℝ)) := by
  convert! first256.join next21 using 1
  ring

private def halfTick : FixedBall := ⟨78000000000000000000000000,400000000000000000000000⟩
private theorem middle_time {u : Triple} (hu : u∈closedBall center radius) :
    u 2/2-277*(wideTick:ℝ)∈Icc 0 (universalStepCap:ℝ) ∧
    halfTick.Contains mesh (u 2/2-277*(wideTick:ℝ)) := by
  have h : ‖u-center‖≤radius := by simpa [mem_closedBall,dist_eq_norm] using hu
  have c:=(norm_le_pi_norm (u-center) 2).trans h
  change |u 2-center 2|≤radius at c
  rw [show center 2=4.3391787008426892 by rfl] at c
  norm_num [abs_le,radius,halfTick,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,
    universalStepCap,wideTick] at c ⊢
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

private theorem d_close : MatrixCertificate.near
    (boxFn (advanceColumnOn halfTick ZeroWide256.b277 ZeroWide256.d277) 2) (994/1000) (3/1000) := by
  decide +kernel
private theorem k_close : MatrixCertificate.near
    (boxFn (advanceColumnOn halfTick ZeroWide256.b277 ZeroWide256.k277) 2) (-472/1000) (3/1000) := by
  decide +kernel

theorem midpoint_column_bounds {u : Triple} (hu : u∈closedBall center radius) :
    |column u (basis 0) (u 2/2) 2-0.994|≤0.003 ∧
    |column u (basis 1) (u 2/2) 2+0.472|≤0.003 := by
  obtain ⟨ht,hb⟩:=middle_time hu
  have z:=first277.first.variable_last (by decide +kernel) (by decide +kernel) ht hb (initial_wide hu) initial_d
  have w:=first277.second.variable_last (by decide +kernel) (by decide +kernel) ht hb (initial_wide hu) initial_k
  rw [show 277*(wideTick:ℝ)+(u 2/2-277*(wideTick:ℝ))=u 2/2 by ring] at z w
  constructor
  · convert! MatrixCertificate.near_sound (z 2) d_close using 1 <;> norm_num [column,Flow]
  · convert! MatrixCertificate.near_sound (w 2) k_close using 1 <;> norm_num [column,Flow]

#print axioms midpoint_column_bounds
end ClosedSimilarity.AxisReturn.ZeroAngle

