import SolitonClassification.ZeroAngleTerminal
import SolitonClassification.ZeroWideStep
import SolitonClassification.ZeroCenterStep
noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open Sixfold (basis)
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000000
def fixedDuration : ℝ := 555*(wideTick:ℝ)
def timeBall : FixedBall := ⟨77890468937284203237410071,152587890625000000000001⟩
def fixed0 : Box := ⟨#[⟨18128252384140608000000000000,1⟩,⟨0,0⟩,⟨-16548754598234365000000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wide0 : Box := ⟨#[⟨18128252384140608000000000000,152587890625000000000001⟩,⟨0,0⟩,⟨-16548754598234365000000000000,152587890625000000000001⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wideLast : Box := ⟨#[⟨-18127850788366954468470575983,132958979470570414488349404⟩,⟨-12889617011935889487683022,39907700974706775026393406⟩,⟨16547654807277284869074129431,153760563306408193032348037⟩,⟨155774035941041678998380897,187346773124976466288984318⟩,⟨0,555000001110⟩,⟨141200765233994737885843679,68561061039124007799186553⟩],rfl⟩
def d0 : Box := ⟨#[⟨0,0⟩,⟨0,0⟩,⟨-10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def k0 : Box := ⟨#[⟨10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def dLast : Box := ⟨#[⟨-911179167037157143961631850,467764739846590578630947040⟩,⟨5136920397459234091759864317,162992220451830358268710795⟩,⟨-21791661600559518805016714015,787265547705822118665117493⟩,⟨-26860303643768230854598928848,844139034707063396834222261⟩,⟨0,555000000001110⟩,⟨-20990509260451100049575016171,163143143977899126665861653⟩],rfl⟩
def kLast : Box := ⟨#[⟨9012224740350708494276747511,859809727137252412783694198⟩,⟨5616989805873514339554705050,277921642884991426745945095⟩,⟨-12758862947431610599875355458,1205299119440309303653959852⟩,⟨-29040593890742030472969202318,1350460260812563964744672362⟩,⟨0,555000000001110⟩,⟨-61028042006530546814674253552,346557857333974399180435396⟩],rfl⟩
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
  rw [show center 0=1.6548754598234365 by rfl] at d
  rw [show center 1=1.8128252384140608 by rfl] at k
  norm_num [radius] at d k
  intro i;fin_cases i <;> norm_num [boxFn,wide0,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,abs_le] <;> constructor <;> linarith
theorem initial_d : BoxContains d0 (seedMap (basis 0)) := by
  intro i;fin_cases i <;> norm_num [d0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]
theorem initial_k : BoxContains k0 (seedMap (basis 1)) := by
  intro i;fin_cases i <;> norm_num [k0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]
theorem residual_time {u : Triple} (hu : u∈closedBall center radius) :
    u 2-fixedDuration∈Icc 0 (universalStepCap:ℝ) ∧ timeBall.Contains mesh (u 2-fixedDuration) ∧ u 2≤fixedDuration+(wideTick:ℝ) := by
  have h : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  have v := (norm_le_pi_norm (u-center) 2).trans h
  change |u 2-center 2|≤radius at v
  rw [show center 2=4.3391787008426892 by rfl] at v
  have b := abs_le.mp v
  norm_num [radius,fixedDuration,wideTick,timeBall,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,universalStepCap,abs_le] at b ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩
theorem of_two_tracks (C : Chain centerTick fixed0 centerEnd (center 2))
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration) : AllReturns := by
  have edge := Chain.single (b:=wideLast) wideTick_valid last_state_small rfl
  have full := J.state.join edge
  apply uniform_root_from_terminal_boxes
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
end ClosedSimilarity.AxisReturn.ZeroAngle
