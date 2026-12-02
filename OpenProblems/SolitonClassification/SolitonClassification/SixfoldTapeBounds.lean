import SolitonClassification.SixfoldTapeSegment
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set Metric SolitonClassification.Rotating
open SolitonClassification.Reflected (Box BoxContains boxFn mesh Flow)
set_option backward.isDefEq.respectTransparency false
def centerStart : Box := ⟨#[⟨23996269478895877000000000000,2⟩,⟨0,0⟩,⟨-27210117464958370000000000000,2⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def centerEnd : Box := ⟨#[⟨-22170524322621343447849859946,22546739608180⟩,⟨29416315549173,7672410298383⟩,⟨-6915950574943884591038878646,23751268592410⟩,⟨134715120544347,23419284358441⟩,⟨0,336000000672⟩,⟨5235987755982866116467067944,10711571349644⟩],rfl⟩
def broadStart : Box := ⟨#[⟨23996269478895877000000000000,38146972656250000000002⟩,⟨0,0⟩,⟨-27210117464958370000000000000,38146972656250000000002⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def broadEnd : Box := ⟨#[⟨-22170524322174573617016102419,5083430839387855647790947⟩,⟨29279507603810553502605,1746083603297191782471278⟩,⟨-6915950574535233015003323965,6307125463436413961095100⟩,⟨96637821496939892078392,6222206933420195936347831⟩,⟨0,336000000672⟩,⟨5235903182144355708370102859,2390872672705044496733282⟩],rfl⟩

theorem exact_center_start : BoxContains centerStart (seed center) := by
  intro i;fin_cases i <;> norm_num [boxFn,centerStart,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,center]

theorem expanded_start {u : Triple} (hu : u∈box) : BoxContains broadStart (seed u) := by
  have h : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have b (i : Fin 3) : |u i-center i|≤radius := (norm_le_pi_norm (u-center) i).trans h
  have d := abs_le.mp (b 0);have k := abs_le.mp (b 1)
  norm_num [center,radius] at d k
  intro i;fin_cases i <;> norm_num [boxFn,broadStart,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,abs_le] <;> constructor <;> linarith

theorem terminal_residual (hp : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2))) :
    ∀i : Fin 3,|residual (Real.pi/6) center i|≤radius/16 := by
  let z := rotatingTrajectory (seed center) (center 2)
  have hh (i : Fin 6) := hp i
  have v := hh 1;have q := hh 3;have a := hh 5
  change (boxFn centerEnd 1).Contains mesh (z 1) at v
  change (boxFn centerEnd 3).Contains mesh (z 3) at q
  change (boxFn centerEnd 5).Contains mesh (z 5) at a
  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  intro i;fin_cases i
  · change |8*z 1|≤radius/16;rw [abs_le];norm_num [radius];constructor <;> linarith
  · change |z 3|≤radius/16;rw [abs_le];norm_num [radius];constructor <;> linarith
  · change |z 5-Real.pi/6|≤radius/16;rw [abs_le];norm_num [radius];constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]

theorem actual_tube_of_chain {h : ℚ} (C : Chain h broadStart broadEnd (center 2+radius)) :
    ∀u∈box,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100) := by
  intro u hu s hs
  have d : ‖u-center‖≤radius := by simpa [box,Metric.mem_closedBall,dist_eq_norm] using hu
  have t := (norm_le_pi_norm (u-center) 2).trans d
  change |u 2-center 2|≤radius at t
  exact C.margin _ (expanded_start hu) s ⟨hs.1,by linarith [hs.2,(abs_le.mp t).2]⟩

theorem center_residual_of_chain {h : ℚ} (C : Chain h centerStart centerEnd (center 2)) :
    ∀i : Fin 3,|residual (Real.pi/6) center i|≤radius/16 :=
  terminal_residual (C.endpoint _ exact_center_start)

#print axioms actual_tube_of_chain
#print axioms center_residual_of_chain
end ClosedSimilarity.AxisReturn.Sixfold.Tape
