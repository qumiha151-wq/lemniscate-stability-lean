import SolitonClassification.Limits.PrimitiveMeans

/-! # A primitive of every quartic polynomial of the double-angle cosine -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

structure Quartic where
  b₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  b₄ : ℝ

namespace Quartic
variable (f : Quartic)

def eval (z : ℝ) := f.b₀+f.b₁*z+f.b₂*z^2+f.b₃*z^3+f.b₄*z^4
def value := f.b₀+f.b₂/2+3*f.b₄/8
def q (z : ℝ) := f.b₁+2*f.b₃/3+(f.b₂/2+3*f.b₄/8)*z+f.b₃/3*z^2+f.b₄/4*z^3
def primitive (t : ℝ) := f.value*t+sin (2*t)/2*f.q (cos (2*t))

theorem q_d (z : ℝ) : HasDerivAt f.q
    (f.b₂/2+3*f.b₄/8+f.b₃/3*(2*z)+f.b₄/4*(3*z^2)) z := by
  apply ((((hasDerivAt_const_mul _).const_add _).add
    (((hasDerivAt_id' z).pow 2).const_mul _)).add
    (((hasDerivAt_id' z).pow 3).const_mul _)).congr_deriv
  norm_num

theorem primitive_d (t : ℝ) :
    HasDerivAt f.primitive (f.eval (cos (2*t))) t := by
  have w := (hasDerivAt_id' t).const_mul 2
  apply ((hasDerivAt_const_mul _).add
    ((w.sin.div_const 2).mul ((f.q_d _).comp t w.cos))).congr_deriv
  simp only [Function.comp_apply,q,value,eval]
  linear_combination -(f.b₂/2+3*f.b₄/8+f.b₃/3*(2*cos (2*t))+f.b₄/4*(3*cos (2*t)^2))*
    sin_sq_add_cos_sq (2*t)

end Quartic

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Quartic.primitive_d
