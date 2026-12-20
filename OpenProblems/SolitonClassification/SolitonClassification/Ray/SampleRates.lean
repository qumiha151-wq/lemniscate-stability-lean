import SolitonClassification.Ray.StressStep

/-! # Exact rescaling of support, curvature, and the accumulated projection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Step

variable {x : Shot} {N s r ε : ℝ}

def K (x : Shot) (s r u : ℝ) := x.k (sample s r u)/r
def V (x : Shot) (s r u : ℝ) := x.v (sample s r u)/r^2
def P (x : Shot) (N s r u : ℝ) := -(x.F (sample s r u)/N)
def Q (x : Shot) (N s r u : ℝ) := x.G (sample s r u)/N
def pot (x : Shot) (N s r ε u : ℝ) := r*x.drop (sample s r u)/N^2 + ε*u

variable (z : Step x N s r ε)
include z

theorem rates (u : ℝ) :
    HasDerivAt (K x s r) (V x s r u) u ∧
    HasDerivAt (V x s r) (-(K x s r u)^3/2 - N/r^3*P x N s r u) u ∧
    HasDerivAt (P x N s r) (-K x s r u*Q x N s r u) u ∧
    HasDerivAt (Q x N s r) (1/(N*r)+K x s r u*P x N s r u) u := by
  have l := z.pos
  have n := z.zone.size
  have d : HasDerivAt (sample s r) (1/r) u :=
    ((hasDerivAt_id' u).div_const r).const_add s
  refine ⟨?_,?_,?_,?_⟩
  · apply (((x.dk _).comp u d).div_const r).congr_deriv
    unfold V
    field_simp
  · apply (((x.dv _).comp u d).div_const (r^2)).congr_deriv
    unfold K P
    field_simp
    ring
  · apply (((x.dF _).comp u d).div_const N).neg.congr_deriv
    unfold K Q
    field_simp
  · apply (((x.dG _).comp u d).div_const N).congr_deriv
    unfold K P
    field_simp
    ring

theorem potential : Above (pot x N s r ε) (fun t => P x N s r t ^ 2) 1 := by
  intro u i
  have l := z.pos
  have n := z.zone.size
  have d : HasDerivAt (sample s r) (1/r) u :=
    ((hasDerivAt_id' u).div_const r).const_add s
  refine ⟨_,((((x.ddrop _).comp u d).const_mul r).div_const (N^2)).add
    ((hasDerivAt_id' u).const_mul ε),?_⟩
  have h := (x.components _).2.2.1.trans (z.zone.stress _ (z.time i))
  unfold P
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h l.le,h]

end Step

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Step.rates
#print axioms ClosedSimilarity.Limits.Ray.Step.potential
