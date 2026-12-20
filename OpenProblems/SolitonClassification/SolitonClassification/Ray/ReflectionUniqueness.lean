import SolitonClassification.Ray.SecondAxis

/-! # Reflection of the actual support equations by global uniqueness -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport
namespace Shot

variable (x : Shot)

def advance (s t : ℝ) : Phase :=
  ![x.k (s+t),x.v (s+t),-x.F (s+t),x.G (s+t)]

def reverse (s t : ℝ) : Phase :=
  ![x.k (s-t),-x.v (s-t),-x.F (s-t),-x.G (s-t)]

theorem advance_d (s t : ℝ) :
    HasDerivAt (x.advance s) (rhs 1 (x.advance s t)) t := by
  have d := (hasDerivAt_id' t).const_add s
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [advance,rhs]
  · apply ((x.dk _).comp t d).congr_deriv; ring
  · apply ((x.dv _).comp t d).congr_deriv; ring
  · apply ((x.dF _).neg.comp t d).congr_deriv; ring
  · apply ((x.dG _).comp t d).congr_deriv; ring

theorem reverse_d (s t : ℝ) :
    HasDerivAt (x.reverse s) (rhs 1 (x.reverse s t)) t := by
  have d := (hasDerivAt_id' t).const_sub s
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [reverse,rhs]
  · apply ((x.dk _).comp t d).congr_deriv; ring
  · apply ((x.dv _).neg.comp t d).congr_deriv; ring
  · apply ((x.dF _).neg.comp t d).congr_deriv; ring
  · apply ((x.dG _).neg.comp t d).congr_deriv; ring

theorem reflection {s : ℝ} (a : x.v s = 0) (b : x.G s = 0) (t : ℝ) :
    x.k (s+t) = x.k (s-t) ∧ x.v (s+t) = -x.v (s-t) ∧
    x.F (s+t) = x.F (s-t) ∧ x.G (s+t) = -x.G (s-t) := by
  have e : x.advance s = x.reverse s := (exists_unique_solution 1 (x.advance s 0)).unique
    ⟨rfl,x.advance_d s⟩ ⟨by simp [advance,reverse,a,b],x.reverse_d s⟩
  have q := congrFun e t
  refine ⟨congrFun q 0,congrFun q 1,?_,congrFun q 3⟩
  exact neg_injective (congrFun q 2)

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.reflection
