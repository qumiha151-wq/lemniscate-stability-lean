import SolitonClassification.AxisRootProfile3
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootAssembly3
open Set (Icc)
open Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open Sixfold (basis)
open Sixfold.Tape
open AxisRootProfile3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000000
def ct : ℚ := (9012006798306977/1208000000000000000:ℚ)
def bt : ℚ := (18899548081113591007629/2533359616000000000000000:ℚ)
def fixedDuration : ℝ := 1207*(bt:ℝ)
def timeBall : FixedBall := ⟨74602705138599464564248426,145519152283668520⟩
def fixed0 : Box := ⟨#[⟨20225831990076477000000000000,1⟩,⟨0,0⟩,⟨-16997539265711240000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wide0 : Box := ⟨#[⟨20225831990076477000000000000,145519152283668520⟩,⟨0,0⟩,⟨-16997539265711240000000000000,145519152283668520⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wideLast : Box := ⟨#[⟨-12730529199187741495767654853,622226867053280898623218⟩,⟨46911092526537683520479,140683843654357170371441⟩,⟨10366180719814560396829881900,520877531532122478103487⟩,⟨23848931473412086421468775,704478919009151147199673⟩,⟨0,1207000002414⟩,⟨-62736879887149614841633213551,349797047724406191785785⟩],rfl⟩
def d0 : Box := ⟨#[⟨0,0⟩,⟨0,0⟩,⟨-10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def k0 : Box := ⟨#[⟨10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def dLast : Box := ⟨#[⟨61453451784711470113187812496,9838990952083659160578742⟩,⟨10465627928301823770302095543,2645171869914181349513418⟩,⟨-65970024487399144048340263454,11036446499880589474862541⟩,⟨28007844139550914047542836988,14314299207695663501713372⟩,⟨0,1207000000002414⟩,⟨-32033085161109871919217497779,4704657055080534531267645⟩],rfl⟩
def kLast : Box := ⟨#[⟨98730723477714261280214350772,16819895764897623346447448⟩,⟨1449464887115622419050562191,4618302475194404198773336⟩,⟨-21479319978687735392647288703,18614019812502108599153923⟩,⟨107551447849126338874685353810,22275677131521091428531787⟩,⟨0,1207000000002414⟩,⟨-45477752149478851466694793233,8049426347614225778539692⟩],rfl⟩
theorem bt_ok : bt∈Icc 0 universalStepCap := by norm_num [bt,universalStepCap]
theorem last_state_small : boxSmall wideLast := by decide +kernel
theorem last_d_small : columnSmall dLast := by decide +kernel
theorem last_k_small : columnSmall kLast := by decide +kernel
theorem last_state : stateStepOn 20 (10^9) timeBall wideLast=stateEnd := by decide +kernel
theorem last_d : advanceColumnOn timeBall wideLast dLast=dEnd := by decide +kernel
theorem last_k : advanceColumnOn timeBall wideLast kLast=kEnd := by decide +kernel
theorem initial_center : BoxContains fixed0 (seed center) := by
  intro j;fin_cases j <;> norm_num [fixed0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,center]
theorem initial_wide {u : Triple} (hu : u∈closedBall center radius) : BoxContains wide0 (seed u) := by
  have h : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  have v (i : Fin 3) : |u i-center i|≤radius := (norm_le_pi_norm (u-center) i).trans h
  have d := abs_le.mp (v 0);have k := abs_le.mp (v 1)
  rw [show center 0=1.699753926571124 by rfl] at d
  rw [show center 1=2.0225831990076477 by rfl] at k
  norm_num [radius] at d k
  intro i;fin_cases i <;> norm_num [boxFn,wide0,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,abs_le] <;> constructor <;> linarith
theorem initial_d : BoxContains d0 (seedMap (basis 0)) := by
  intro i;fin_cases i <;> norm_num [d0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]
theorem initial_k : BoxContains k0 (seedMap (basis 1)) := by
  intro i;fin_cases i <;> norm_num [k0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]
theorem residual_time {u : Triple} (hu : u∈closedBall center radius) :
    u 2-fixedDuration∈Icc 0 (universalStepCap:ℝ) ∧ timeBall.Contains mesh (u 2-fixedDuration) ∧ u 2≤fixedDuration+(bt:ℝ) := by
  have h : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  have v := (norm_le_pi_norm (u-center) 2).trans h
  change |u 2-center 2|≤radius at v
  rw [show center 2=9.012006798306977 by rfl] at v
  have b := abs_le.mp v
  norm_num [radius,fixedDuration,bt,timeBall,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,universalStepCap,abs_le] at b ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩
theorem of_two_tracks (C : Chain ct fixed0 centerEnd (center 2))
    (J : Joint bt wide0 wideLast d0 dLast k0 kLast fixedDuration) : conclusion := by
  have edge := Chain.single (b:=wideLast) bt_ok last_state_small rfl
  have full := J.state.join edge
  apply root_from_terminal_boxes
  · intro u hu t ht
    exact full.margin _ (initial_wide hu) t ⟨ht.1,ht.2.trans (residual_time hu).2.2⟩
  · exact C.endpoint _ initial_center
  · intro u hu
    obtain ⟨ht,hb,_⟩ := residual_time hu
    have z := state_variable_last J.state last_state_small ht hb (initial_wide hu)
    rw [last_state,show fixedDuration+(u 2-fixedDuration)=u 2 by ring] at z;exact z
  · intro u hu
    obtain ⟨ht,hb,_⟩ := residual_time hu
    have z := J.first.variable_last last_state_small last_d_small ht hb (initial_wide hu) initial_d
    rw [last_d,show fixedDuration+(u 2-fixedDuration)=u 2 by ring] at z;exact z
  · intro u hu
    obtain ⟨ht,hb,_⟩ := residual_time hu
    have z := J.second.variable_last last_state_small last_k_small ht hb (initial_wide hu) initial_k
    rw [last_k,show fixedDuration+(u 2-fixedDuration)=u 2 by ring] at z;exact z
#print axioms of_two_tracks
end ClosedSimilarity.AxisReturn.AxisRootAssembly3
