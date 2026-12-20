import SolitonClassification.Reflection.BudgetContinuity

/-! # The second-order identity before any quotient is taken -/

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

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)

def realEnd (j : ℕ) (H : ℝ) (v : State) :=
  coreRe (small j H) 0 v.1.2 v.2.1.1 (phase j)

theorem phase_twice (j : ℕ) : 2*phase j=((j:ℤ):ℝ)*cycle := by
  rw [phase];push_cast;ring

include h

theorem budget_zero : budget z j H 0=0 := by
  simp only [budget,Arc.argument,asArc,h.ode.init,initial,mul_zero]
  rw [endpoint_sine _ _ _ _ 0 (by norm_num),mul_zero,sin_zero,zero_mul,sub_zero]

theorem budget_end :
    budget z j H 1=sin (2*(z 1).2.1.2)*realEnd j H (z 1)-small j H^2*(z 1).2.2 := by
  simp only [budget,Arc.argument,asArc,h.hit,mul_one]
  rw [endpoint_sine _ _ _ _ _ (phase_twice j)]
  rfl

theorem correction (p : 0<j) :
    sin (2*(z 1).2.1.2)*realEnd j H (z 1)=small j H^2*(z 1).2.2 := by
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) zero_lt_one h.budget_c
    (fun _ a => h.budget_d p a)
  rw [h.budget_zero,sub_zero,sub_zero,div_one,h.budget_end] at e
  exact sub_eq_zero.mp e.symm

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.correction
