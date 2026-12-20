import SolitonClassification.Gap.PolarResidue

/-! # Derivative of the compensating polynomial along a path in any time coordinate. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

variable {x y : ℝ → ℝ} {u v t : ℝ} (a : HasDerivAt x u t) (c : HasDerivAt y v t)
include a c

theorem fourthR_d (b : Cubic) : HasDerivAt (fun t => fourthR b (x t) (y t))
    (dFourthR b (x t) (y t) u v) t := by
  apply ((((a.pow 4).const_mul (r₁ b)).add
    (((a.pow 2).const_mul (r₂ b)).mul (c.pow 2))).add ((c.pow 4).const_mul (r₃ b))).congr_deriv
  norm_num [dFourthR]
  ring

theorem fourthI_d (b : Cubic) : HasDerivAt (fun t => fourthI b (x t) (y t))
    (dFourthI b (x t) (y t) u v) t := by
  apply ((((a.pow 3).const_mul (i₁ b)).mul c).add
    ((a.const_mul (i₂ b)).mul (c.pow 3))).congr_deriv
  norm_num [dFourthI]
  ring

omit a in
theorem polynomial_d (k : ℝ) : HasDerivAt (fun t => poly k (y t)) (poly' k (y t)*v) t := by
  apply ((((((c.pow 3).const_mul (3/8)).add ((c.pow 2).const_mul (7/16*k))).add
    (c.const_mul (35/64*k^2))).add_const (105/128*k^3)).neg).congr_deriv
  norm_num [poly']
  ring

theorem potential_d (b : Cubic) (k : ℝ) : HasDerivAt (fun t => potential b k (x t) (y t))
    (action b k (x t) (y t) u v) t := by
  apply ((fourthR_d a c b).ofReal_comp.add (((fourthI_d a c b).sub
    ((a.mul (polynomial_d c k)).const_mul (16*beta b/35))).ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [action]
  push_cast
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.potential_d
