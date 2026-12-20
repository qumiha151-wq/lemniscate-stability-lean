import SolitonClassification.Gap.FrozenProjection

/-! # A primitive of the remaining error and its exact endpoint difference -/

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

open Exponential
namespace Support
variable (s : Support)


def net (k t : ℝ) := conj (s.E 0)*s.E t/(s.scale:ℂ)-s.primitive drift k t+
    (s.U t:ℂ)*defect drift k
def quotient := (spin (2*s.α)-1)/((s.scale:ℂ)*s.α)
def residue (k : ℝ) := s.quotient*(‖s.E 0‖:ℂ)^2-3*defect drift k

theorem net_inc (k : ℝ) :
    s.net k s.l-s.net k 0=conj (s.E 0)*(s.E s.l-s.E 0)/(s.scale:ℂ)-
      3*s.α*defect drift k := by
  have h := s.primitive_period drift k 0
  rw [zero_add] at h
  rw [net,net,h]
  have e : (s.U s.l:ℂ)-s.U 0= -3*(s.α:ℂ) := by exact_mod_cast s.U_inc
  linear_combination defect drift k*e

end Support

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem net_d (k t : ℝ) :
    HasDerivAt (s.net k) ((s.dU t:ℂ)*s.error k t) t := by
  apply (((((d.rate_E t).const_mul (conj (s.E 0))).div_const (s.scale:ℂ)).sub
    (d.primitive_d drift k t)).add ((s.U_d t).ofReal_comp.mul_const (defect drift k))).congr_deriv
  have i : (s.scale:ℂ)≠0 := by exact_mod_cast s.scale_pos.ne'
  unfold Support.error Support.dU
  field_simp

theorem net_return (k : ℝ) : s.net k s.l-s.net k 0=(s.α:ℂ)*s.residue k := by
  have i : (s.scale:ℂ)≠0 := by exact_mod_cast s.scale_pos.ne'
  have j : (s.α:ℂ)≠0 := by exact_mod_cast d.nonzero
  rw [s.net_inc,s.E_return,Support.residue,Support.quotient,←Complex.ofReal_pow,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  field_simp

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.net_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.net_return
