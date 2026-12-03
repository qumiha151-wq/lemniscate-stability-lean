import SolitonClassification.ZeroAngleActualReturns
import SolitonClassification.ZeroAngleActualInflection
import SolitonClassification.ZeroAngleOrigin
import SolitonClassification.ZeroAngleBernoulli

/-! The selected physical branch, including the midpoint of its zero-angle member. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric SolitonClassification.Rotating

abbrev AngleInterval := {θ : ℝ // |θ|≤radius}
def branch (θ : AngleInterval) : Triple := Classical.choose (all_small_angles θ.val θ.property)

theorem branch_spec (θ : AngleInterval) :
    branch θ∈closedBall center radius ∧ residual θ.val (branch θ)=0 ∧
    ∀w∈closedBall center radius,residual θ.val w=0 → w=branch θ :=
  Classical.choose_spec (all_small_angles θ.val θ.property)

theorem branch_lipschitz : LipschitzWith 1 branch := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  change ‖branch θ-branch φ‖≤(1:ℝ)*dist (θ:ℝ) (φ:ℝ)
  simpa only [one_mul,Real.dist_eq] using root_parameters_lipschitz wide_track
    (branch_spec θ).1 (branch_spec φ).1 (branch_spec θ).2.1 (branch_spec φ).2.1

theorem branch_lipschitz_refined : LipschitzWith (19/20) branch := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  change ‖branch θ-branch φ‖≤(19/20:ℝ)*dist (θ:ℝ) (φ:ℝ)
  simpa only [Real.dist_eq] using root_parameters_lipschitz_refined wide_track
    (branch_spec θ).1 (branch_spec φ).1 (branch_spec θ).2.1 (branch_spec φ).2.1

theorem branch_injective : Function.Injective branch := by
  intro θ φ h
  have a := (branch_spec θ).2.1
  rw [h] at a
  have x : rotatingAngle (seed (branch φ)) (branch φ 2)-θ.val=0 := congrFun a 2
  have y : rotatingAngle (seed (branch φ)) (branch φ 2)-φ.val=0 := congrFun (branch_spec φ).2.1 2
  exact Subtype.ext (by linarith)

theorem zero_midpoint {u : Triple} (hu : u∈closedBall center radius) (hz : residual 0 u=0) :
    rotatingX (seed u) (u 2/2)=0 ∧ rotatingY (seed u) (u 2/2)=0 :=
  root_through_origin center_track wide_track hu hz

theorem branch_differential (θ : AngleInterval) : Function.Bijective (shotJacobian (branch θ)) :=
  regular_on_box (branch_spec θ).1

theorem branch_half_inflection (θ : AngleInterval) :
    ∃t∈Ioo 0 (branch θ 2),rotatingK (seed (branch θ)) t=0 ∧
      deriv (rotatingK (seed (branch θ))) t<0 ∧ ∀s∈Icc 0 (branch θ 2),
        rotatingK (seed (branch θ)) s=0 → s=t := half_inflection (branch_spec θ).1

#print axioms branch_spec
#print axioms branch_lipschitz
#print axioms branch_lipschitz_refined
#print axioms branch_injective
#print axioms zero_midpoint
#print axioms branch_differential
#print axioms branch_half_inflection
end ClosedSimilarity.AxisReturn.ZeroAngle
