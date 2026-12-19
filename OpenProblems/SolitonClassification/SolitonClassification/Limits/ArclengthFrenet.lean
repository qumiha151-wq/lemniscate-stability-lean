import SolitonClassification.Limits.NormalProjection

/-! # All four Frenet equations in actual arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

def curve := r.point ∘ r.phaseAt
def tangent := r.direction ∘ r.phaseAt
def k := r.curvature ∘ r.phaseAt
def v := r.slope ∘ r.phaseAt
def acc := r.acceleration ∘ r.phaseAt

theorem arc_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} {a : E} (d : HasDerivAt f (r.speed (r.phaseAt s) • a) (r.phaseAt s)) :
    HasDerivAt (f ∘ r.phaseAt) a s := by
  apply (d.scomp s (r.phase_d s)).congr_deriv
  rw [inv_smul_smul₀ (r.speed_pos _).ne']

theorem curve_d (s : ℝ) : HasDerivAt r.curve (r.tangent s) s := by
  apply r.arc_deriv
  rw [Complex.real_smul]
  exact r.point_d _

theorem tangent_d (s : ℝ) :
    HasDerivAt r.tangent ((r.k s:ℂ)*Complex.I*r.tangent s) s := by
  apply r.arc_deriv
  apply (r.direction_d _).congr_deriv
  rw [Complex.real_smul,Complex.ofReal_mul,k,tangent]
  simp only [Function.comp_apply]
  ring

theorem k_d (s : ℝ) : HasDerivAt r.k (r.v s) s := r.arc_deriv (r.curvature_d _)
theorem v_d (s : ℝ) : HasDerivAt r.v (r.acc s) s := r.arc_deriv (r.slope_d _)

theorem k_c : Continuous r.k := continuous_iff_continuousAt.mpr fun t => (r.k_d t).continuousAt

theorem acc_c : Continuous r.acc := by
  change Continuous (fun s => r.A*force r.z (r.phaseAt s)-r.k s^3/2)
  exact (continuous_const.mul ((at_c (normal r.z)).comp r.phaseAt.continuous)).sub
    ((r.k_c.pow _).div_const _)

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.curve_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.tangent_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.k_d
#print axioms ClosedSimilarity.Limits.Branch.ArcData.v_d
