import SolitonClassification.Reflection.ArclengthSymmetry

/-! # Unit-speed Frenet data for a globally reflected solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

def curve := p.point ∘ p.parameter
def tangent := p.direction ∘ p.parameter
def k := p.curvature ∘ p.parameter
def v := p.slope ∘ p.parameter
def acc := p.acceleration ∘ p.parameter
def headingAt := p.heading ∘ p.parameter

theorem change_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} {a : E} (d : HasDerivAt f (p.speed (p.parameter s) • a) (p.parameter s)) :
    HasDerivAt (f ∘ p.parameter) a s := by
  apply (d.scomp s (p.parameter_d s)).congr_deriv
  rw [inv_smul_smul₀ (p.speed_pos _).ne']

theorem curve_d (s : ℝ) : HasDerivAt p.curve (p.tangent s) s := by
  apply p.change_time
  rw [Complex.real_smul]
  exact p.point_d _

theorem tangent_d (s : ℝ) :
    HasDerivAt p.tangent ((p.k s:ℂ)*Complex.I*p.tangent s) s := by
  apply p.change_time
  apply (p.direction_d _).congr_deriv
  simp only [Complex.real_smul,Complex.ofReal_mul,k,tangent,Function.comp_apply]
  ring

theorem k_d (s : ℝ) : HasDerivAt p.k (p.v s) s := p.change_time (p.curvature_d _)
theorem v_deriv (s : ℝ) : HasDerivAt p.v (p.acc s) s := p.change_time (p.slope_d _)
theorem k_c : Continuous p.k := continuous_iff_continuousAt.mpr fun s => (p.k_d s).continuousAt
theorem acc_c : Continuous p.acc := p.acceleration_c.comp p.parameter.continuous

theorem tangent_eq (s : ℝ) : p.tangent s=spin (p.headingAt s) := p.unit _
theorem tangent_unit (s : ℝ) : ‖p.tangent s‖=1 := p.length_one _
theorem headingAt_c : Continuous p.headingAt := p.heading_c.comp p.parameter.continuous

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.tangent_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.k_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.v_deriv
