import SolitonClassification.Limits.PhaseFrame
import SolitonClassification.Limits.TangentialLaw

/-! # Generator-weighted position in the stress frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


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

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.along_d
#print axioms ClosedSimilarity.Limits.Profile.across_d
