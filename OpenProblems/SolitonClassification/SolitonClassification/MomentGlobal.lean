import SolitonClassification.MomentModel
import SolitonClassification.MomentScaleFlow

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

namespace Placement
variable {m : Marked} (l : Placement m)

def flowX := unscale l.d l.u (Motion.normalX l.seed)
def flowY := unscale l.d l.v (Motion.normalY l.seed)

theorem evolution : Flow m.curve l.flowX l.flowY := by
  apply unscale_law l.pos l.u l.v (Motion.normalEvolution_is_pure_normal l.seed)
  · funext s
    rw [unscale,mul_zero,restore,Motion.normalX_initial]
    change l.x0 (l.d*s)/l.d-l.u = m.curve.x s
    rw [x0,mul_div_cancel_left₀ _ l.pos.ne',mul_div_cancel_left₀ _ l.pos.ne',add_sub_cancel_right]
  · funext s
    rw [unscale,mul_zero,restore,Motion.normalY_initial]
    change l.y0 (l.d*s)/l.d-l.v = m.curve.y s
    rw [y0,mul_div_cancel_left₀ _ l.pos.ne',mul_div_cancel_left₀ _ l.pos.ne',add_sub_cancel_right]

def label (t s : ℝ) :=
  Motion.normalParameter l.seed (logClock (l.d^4*t)) (l.d*s)/l.d

theorem label_shift (t s : ℝ) :
    l.label t (s+m.curve.period)=l.label t s+m.curve.period := by
  have d := Motion.normalParameter_period_add l.seed (logClock (l.d^4*t)) (l.d*s)
  change Motion.normalParameter _ _ (l.d*s+l.d*m.curve.period)=
    Motion.normalParameter _ _ (l.d*s)+l.d*m.curve.period at d
  rw [label,mul_add,d,add_div,mul_div_cancel_left₀ _ l.pos.ne']
  rfl

theorem label_deriv (t s : ℝ) : 0<deriv (l.label t) s := by
  let τ := logClock (l.d^4*t)
  let g := Motion.physicalField l.seed
  have r := ((scalarFlow_hasDerivAt_initial g τ (l.d*s)).comp s
    ((hasDerivAt_id' s).const_mul l.d)).div_const l.d
  have e : deriv (l.label t) s = (scalarJacobian g τ (l.d*s)*(l.d*1))/l.d := r.deriv
  rw [e]
  exact div_pos (mul_pos (scalarJacobian_pos _ _ _) (mul_pos l.pos one_pos)) l.pos

theorem label_bijective (t : ℝ) : Function.Bijective (l.label t) := by
  have d := scalarFlow_bijective (Motion.physicalField l.seed) (logClock (l.d^4*t))
  constructor
  · intro x y e
    have g := (div_left_inj' l.pos.ne').mp e
    exact mul_left_cancel₀ l.pos.ne' (d.injective g)
  · intro y
    obtain ⟨x,hx⟩ := d.surjective (l.d*y)
    refine ⟨x/l.d,?_⟩
    rw [label,mul_div_cancel₀ _ l.pos.ne',Motion.normalParameter,hx,mul_div_cancel_left₀ _ l.pos.ne']

end Placement

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.evolution
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.label_shift
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.label_deriv
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.label_bijective
