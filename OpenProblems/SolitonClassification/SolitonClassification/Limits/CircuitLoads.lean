import SolitonClassification.Limits.CircuitBounds

/-! # Resolve the force into longitudinal and transverse components -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

open Radius
namespace Circuit
variable (p : Circuit)

theorem tangential_d (x : ℝ) :
    HasDerivAt p.tangential (p.a-p.slow.h*p.slow.K x*p.slow.F x) x := p.dG x

theorem scaled_force_d (x : ℝ) :
    HasDerivAt p.slow.F (p.slow.h*p.slow.K x*p.tangential x-p.b) x := p.dF x

def along (x : ℝ) := p.slow.cosine x*p.tangential x-p.slow.v x*p.slow.F x
def across (x : ℝ) := -p.slow.v x*p.tangential x-p.slow.cosine x*p.slow.F x

theorem normal_load {x : ℝ} (i : 0<p.slow.w x) :
    p.slow.F x= -p.along x*p.slow.v x-p.across x*p.slow.cosine x := by
  rw [along,across]
  linear_combination -p.slow.F x*p.slow.angle_sum i

theorem tangent_load {x : ℝ} (i : 0<p.slow.w x) :
    p.tangential x=p.along x*p.slow.cosine x-p.across x*p.slow.v x := by
  rw [along,across]
  linear_combination -p.tangential x*p.slow.angle_sum i

theorem along_d {x : ℝ} (i : 0<p.slow.w x) :
    HasDerivAt p.along
      (p.a*p.slow.cosine x+p.b*p.slow.v x+p.across x*p.slow.twist x) x := by
  apply (((p.slow.cosine_d i).mul (p.tangential_d _)).sub
    ((p.slow.v_relative i).mul (p.scaled_force_d _))).congr_deriv
  rw [Motion.relative,across];ring

theorem across_d {x : ℝ} (i : 0<p.slow.w x) :
    HasDerivAt p.across
      (p.b*p.slow.cosine x-p.a*p.slow.v x-p.along x*p.slow.twist x) x := by
  apply ((((p.slow.v_relative i).neg).mul (p.tangential_d _)).sub
    ((p.slow.cosine_d i).mul (p.scaled_force_d _))).congr_deriv
  rw [Motion.relative,along];simp only [Pi.neg_apply];ring

theorem load_sq {x : ℝ} (i : 0<p.slow.w x) :
    p.along x^2+p.across x^2=p.tangential x^2+p.slow.F x^2 := by
  rw [along,across]
  linear_combination (p.tangential x^2+p.slow.F x^2)*p.slow.angle_sum i

theorem load_bounds {x : ℝ} (i : 0<p.slow.w x) :
    |p.along x|≤2*universal ∧ |p.across x|≤2*universal := by
  have v := (p.load_sq i).le.trans (p.load_cap x)
  constructor
  · nlinarith [sq_abs (p.along x),sq_nonneg (p.across x),universal_large]
  nlinarith [sq_abs (p.across x),sq_nonneg (p.along x),universal_large]

end Circuit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Circuit.along_d
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.across_d
#print axioms ClosedSimilarity.Limits.Exponential.Circuit.load_bounds
