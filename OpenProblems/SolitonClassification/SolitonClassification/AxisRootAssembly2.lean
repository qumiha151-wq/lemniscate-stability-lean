import SolitonClassification.AxisRootProfile2
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootAssembly2
open Set (Icc)
open Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open Sixfold (basis)
open Sixfold.Tape
open AxisRootProfile2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000000
def ct : ℚ := (822362224888693/110200000000000000:ℚ)
def bt : ℚ := (1724618584655875817961/231106150400000000000000:ℚ)
def fixedDuration : ℝ := 1101*(bt:ℝ)
def timeBall : FixedBall := ⟨74624521023989225654593396,291038304567337038⟩
def fixed0 : Box := ⟨#[⟨13504867971136052000000000000,1⟩,⟨0,0⟩,⟨-11202356876920174000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wide0 : Box := ⟨#[⟨13504867971136052000000000000,291038304567337038⟩,⟨0,0⟩,⟨-11202356876920174000000000000,291038304567337038⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wideLast : Box := ⟨#[⟨-23072200479343531361519703408,346234810805421036543192⟩,⟨-48177766194183570515098597,120970772510381317888266⟩,⟨9768641921249689533445939633,331907171911244238834989⟩,⟨93583495366869065872542349,382052060788186272871393⟩,⟨0,1101000002202⟩,⟨63004035417452685573762969005,171006315423501783078863⟩],rfl⟩
def d0 : Box := ⟨#[⟨0,0⟩,⟨0,0⟩,⟨-10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def k0 : Box := ⟨#[⟨10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def dLast : Box := ⟨#[⟨-38044664897755697184510769441,7118872639025189022105047⟩,⟨18880019530541033049841909020,2843159005831992743952699⟩,⟨-64586633514342406302208119304,9180293682076492051071336⟩,⟨-75941245406949509634236430638,9765573464352094210010245⟩,⟨0,1101000000002202⟩,⟨-49302365570939408843188414743,2858203909629042257718241⟩],rfl⟩
def kLast : Box := ⟨#[⟨-1758449579157352368945089592,6508740974032881431621678⟩,⟨18100410298476113676901792870,2444473610262031976116825⟩,⟨-4222071907793610791841346073,7120166022447378614064028⟩,⟨-35393117529345355767519655076,7847581878521269176514100⟩,⟨0,1101000000002202⟩,⟨-102561855789181732563850135193,2629608489623701159889639⟩],rfl⟩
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
  rw [show center 0=1.1202356876920174 by rfl] at d
  rw [show center 1=1.3504867971136052 by rfl] at k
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
  rw [show center 2=8.22362224888693 by rfl] at v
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
end ClosedSimilarity.AxisReturn.AxisRootAssembly2
