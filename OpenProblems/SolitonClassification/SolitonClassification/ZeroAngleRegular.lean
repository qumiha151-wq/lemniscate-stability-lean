import SolitonClassification.ZeroAngleAssembly

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold (basis matrixOp)
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

theorem track_tube
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) {t : ℝ} (ht : t∈Icc 0 (u 2)) :
    outerTubeMargin (rotatingTrajectory (seed u) t) (1/100) := by
  have edge := Chain.single (b:=wideLast) wideTick_valid last_state_small rfl
  exact (J.state.join edge).margin _ (initial_wide hu) _ ⟨ht.1,ht.2.trans (residual_time hu).2.2⟩

theorem track_contraction
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) :
    ‖ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp (shotJacobian u)‖≤7/10 := by
  have tube : rotatingTrajectory (seed u) (u 2)∈outerTube :=
    outerTube_of_margin (track_tube J hu (t:=u 2) ⟨(positive_time hu).le,le_rfl⟩) (by simp)
  obtain ⟨ht,hb,_⟩ := residual_time hu
  have e0 := state_variable_last J.state last_state_small ht hb (initial_wide hu)
  have e1 := J.first.variable_last last_state_small last_d_small ht hb (initial_wide hu) initial_d
  have e2 := J.second.variable_last last_state_small last_k_small ht hb (initial_wide hu) initial_k
  have time : fixedDuration+(u 2-fixedDuration)=u 2 := by ring
  rw [time,last_state] at e0;rw [time,last_d] at e1;rw [time,last_k] at e2
  exact terminal_contraction tube e0 e1 e2

theorem track_regular
    (J : Joint wideTick wide0 wideLast d0 dLast k0 kLast fixedDuration)
    {u : Triple} (hu : u∈closedBall center radius) : Function.Bijective (shotJacobian u) := by
  let A := shotJacobian u
  let E := ContinuousLinearMap.id ℝ Triple-(matrixOp P).comp A
  have normE : ‖E‖≤7/10 := track_contraction J hu
  have inj : Function.Injective A := by
    intro x y ex
    have eq : E (x-y)=x-y := by simp [E,map_sub,ex]
    have v := (E.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right normE (norm_nonneg (x-y)))
    rw [eq] at v
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj⟩

#print axioms track_regular
end ClosedSimilarity.AxisReturn.ZeroAngle
