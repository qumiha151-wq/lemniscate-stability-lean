import SolitonClassification.AxisRootProfile0
noncomputable section
namespace ClosedSimilarity.AxisReturn.AxisRootAssembly0
open Set (Icc)
open Metric SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open Sixfold (basis)
open Sixfold.Tape
open AxisRootProfile0
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000000
def ct : ℚ := (1135762385235897/152200000000000000:ℚ)
def bt : ℚ := (37216661845513388521/4987289600000000000000:ℚ)
def fixedDuration : ℝ := 760*(bt:ℝ)
def timeBall : FixedBall := ⟨74623012067993801474853194,9313225746154785158⟩
def fixed0 : Box := ⟨#[⟨4758951071838589000000000000,1⟩,⟨0,0⟩,⟨-3811513445299267700000000000,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wide0 : Box := ⟨#[⟨4758951071838589000000000000,9313225746154785158⟩,⟨0,0⟩,⟨-3811513445299267700000000000,9313225746154785158⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def wideLast : Box := ⟨#[⟨-23042155313944092018145097239,110254651378549387643172⟩,⟨-49773037228119456233595876,38225110469394035618310⟩,⟨7818210432962117615007256372,97990443825355836891132⟩,⟨59820839327716971329099338,112378066091944645358813⟩,⟨0,760000001520⟩,⟨31587881430601845717081480888,54625333110200739812674⟩],rfl⟩
def d0 : Box := ⟨#[⟨0,0⟩,⟨0,0⟩,⟨-10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def k0 : Box := ⟨#[⟨10000000000000000000000000000,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],rfl⟩
def dLast : Box := ⟨#[⟨12380549435293349453237304383,781699957353465537736761⟩,⟨-444986247329999781985244729,296817716592726446291449⟩,⟨18758347434105382592440080121,965655093550697507264422⟩,⟨17497160247224000990525938677,1036666617770435845510223⟩,⟨0,760000000001520⟩,⟨-10726247819871317660769406082,337802911074292347666448⟩],rfl⟩
def kLast : Box := ⟨#[⟨8539345568940738991628092951,552767974829439976670865⟩,⟨-7449487248766228944309302157,225223233524028546062643⟩,⟨16673663050121607396345262461,672240521046071455516866⟩,⟨17950184710177347161092029904,708002519731888793712725⟩,⟨0,760000000001520⟩,⟨34081358933721270550303804004,205153828725327832030584⟩],rfl⟩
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
  rw [show center 0=0.38115134452992677 by rfl] at d
  rw [show center 1=0.4758951071838589 by rfl] at k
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
  rw [show center 2=5.678811926179485 by rfl] at v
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
end ClosedSimilarity.AxisReturn.AxisRootAssembly0
