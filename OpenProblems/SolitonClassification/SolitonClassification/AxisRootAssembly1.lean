import SolitonClassification.AxisRootProfile1
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootAssembly1
open Set (Icc)
open Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open Sixfold (basis)
open Sixfold.Tape
open AxisRootProfile1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000000
def ct : ℚ := (6498190601749599/871000000000000000:ℚ)
def bt : ℚ := (851730838583041018253/114163712000000000000000:ℚ)
def fixedDuration : ℝ := 870*(bt:ℝ)
def timeBall : FixedBall := ⟨74606089542904007131267770,2328306436538696291⟩
def fixed0 : Box := ⟨#[⟨19938037859302670000000000000,1⟩,⟨0,0⟩,⟨-16742848235233003000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wide0 : Box := ⟨#[⟨19938037859302670000000000000,2328306436538696291⟩,⟨0,0⟩,⟨-16742848235233003000000000000,2328306436538696291⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wideLast : Box := ⟨#[⟨-7960137022896768230825036037,139642931433398591015237⟩,⟨2016100454419595912417617,24213323990495977523665⟩,⟨4683837965039287242312333221,112293644890948655065087⟩,⟨-46790651330333026274309587,131259482423392079213992⟩,⟨0,870000001740⟩,⟨-31356539365592881733456256153,91278807028964469292138⟩],rfl⟩
def d0 : Box := ⟨#[⟨0,0⟩,⟨0,0⟩,⟨-10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def k0 : Box := ⟨#[⟨10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def dLast : Box := ⟨#[⟨-22372076894858346594030658092,737581643454386416746002⟩,⟨-5628557404439663715881388604,155855924971168841556246⟩,⟨32209600262904986470520642177,824178224126406335636706⟩,⟨-2390333923221300664712133187,1027941095902443748843634⟩,⟨0,870000000001740⟩,⟨10405368176069017144510822697,408901821561359499279759⟩],rfl⟩
def kLast : Box := ⟨#[⟨-52617619536193086935659132572,1628999071190747150466607⟩,⟨-5570229345532211822867742681,346984868603066087724381⟩,⟨18603735519399733842080194257,1627038645608293691473540⟩,⟨-18799478099764916256088836825,1877152165801576486724682⟩,⟨0,870000000001740⟩,⟨-49241039565204282552271297210,939141808919293561715919⟩],rfl⟩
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
  rw [show center 0=1.6742848235233003 by rfl] at d
  rw [show center 1=1.993803785930267 by rfl] at k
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
  rw [show center 2=6.498190601749599 by rfl] at v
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
end ClosedSimilarity.AxisReturn.AxisRootAssembly1
