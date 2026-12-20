import SolitonClassification.Limits.QuadraticSource

/-! # Four zero-mean primitives for the adjoint calculation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def H₁ (x y : ℝ) := r+((x^2/2+y^2)/3) • G-(x*y/6) • (U*u^1)
def H₂ (x y : ℝ) := -(U*u^0)+((x^2+y^2/2)/3) • (U*u^1)-(x*y/6) • G
def H₃ (x y : ℝ) := (-x/6) • G-(y/6) • (U*u^1)
def H₄ (x y : ℝ) := (-2*x/3) • (U*u^1)+(2*y/3) • G

def principal (q : Quad) (x y : ℝ) :=
  pair (H₁ x y) (q.dx x y)+pair (H₂ x y) (q.dy x y)+pair (H₃ x y) (q.val x y)

def crossTerm (q : Quad) (x y : ℝ) := pair (H₄ x y) (q.val x y)

theorem row_one (x y : ℝ) (f : Wave) :
    pair (H₁ x y) f=pair r f+(x^2/2+y^2)/3*pair G f-x*y/6*pair (U*u^1) f := by
  simp only [H₁,pair,sub_mul,add_mul,smul_mul_assoc,map_sub,map_add,map_smul,smul_eq_mul]

theorem row_two (x y : ℝ) (f : Wave) :
    pair (H₂ x y) f= -pair (U*u^0) f+(x^2+y^2/2)/3*pair (U*u^1) f-x*y/6*pair G f := by
  simp only [H₂,pair,sub_mul,add_mul,neg_mul,smul_mul_assoc,map_sub,map_add,map_neg,map_smul,
    smul_eq_mul]

theorem row_three (x y : ℝ) (f : Wave) :
    pair (H₃ x y) f= -x/6*pair G f-y/6*pair (U*u^1) f := by
  simp only [H₃,pair,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]

theorem row_four (x y : ℝ) (f : Wave) :
    pair (H₄ x y) f= -2*x/3*pair (U*u^1) f+2*y/3*pair G f := by
  simp only [H₄,pair,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.row_one
#print axioms ClosedSimilarity.Limits.Selected.row_two
#print axioms ClosedSimilarity.Limits.Selected.row_three
#print axioms ClosedSimilarity.Limits.Selected.row_four
