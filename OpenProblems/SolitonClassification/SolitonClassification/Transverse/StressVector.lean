import SolitonClassification.Transverse.MovingSupport

/-! # Differentiating the stress vector divided by its square-root scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def rootVector (s : ℝ) := p.flow.W s/(p.flow.r s:ℂ)
def axisRate (s : ℝ) : ℂ :=
  2*(p.flow.F s*Complex.I*p.flow.T s-p.flow.e s*(p.flow.v s*p.flow.F s))
def rootRate (s : ℝ) : ℂ :=
  p.flow.F s*Complex.I*p.flow.T s-p.flow.e s*(p.flow.v s*p.flow.F s)/2

theorem tangent_form (i : t ∈ Icc 0 rightTime) :
    p.flow.T t = p.flow.e t*((p.flow.m t:ℂ)^2-Complex.I*p.flow.v t) := by
  obtain ⟨a,b⟩ := p.z.exact_oval right_pos p.clear _ i
  simpa only [ClosedSimilarity.Limits.wave,a,b] using p.flow.tangent_phase (p.live i) a b

theorem root_ne (i : t ∈ Icc 0 rightTime) : (p.flow.r t:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (p.flow.r_pos (p.live i)).ne'

theorem radius_sq (s : ℝ) : (p.flow.r s:ℂ)^2 = 2*p.flow.w s := by
  exact_mod_cast p.flow.r_sq s

theorem root_form (i : t ∈ Icc 0 rightTime) :
    p.rootVector t = p.flow.r t*p.flow.e t/2 := by
  rw [rootVector,p.flow.w_factor (p.live i),div_eq_iff (p.root_ne i)]
  linear_combination -(p.flow.e t/2) * p.radius_sq t

theorem axis_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.flow.e (p.axisRate t/(p.flow.r t:ℂ)^2) t := by
  have h := p.live i
  have x := Complex.ofReal_ne_zero.mpr h.ne'
  apply ((p.flow.W_d t).div (p.flow.w_d h).ofReal_comp x).congr_deriv
  rw [axisRate,p.flow.w_factor h,p.radius_sq]
  push_cast
  field_simp

theorem root_d (i : t ∈ Icc 0 rightTime) :
    HasDerivAt p.rootVector (p.rootRate t/p.flow.r t) t := by
  have a := p.root_ne i
  have h := p.live i
  apply ((p.flow.W_d t).div (p.flow.r_d h).ofReal_comp a).congr_deriv
  rw [rootRate,p.flow.w_factor h,show (p.flow.w t:ℂ) = (p.flow.r t:ℂ)^2/2 by
    rw [p.radius_sq];ring]
  push_cast
  field_simp

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.root_d
#print axioms ClosedSimilarity.Limits.Ray.Trip.axis_d
