import SolitonClassification.Gap.CommonBounds

/-! # The local relative error is small even at the least stress. -/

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

def err (t : ℝ) := budget*(s.ε/s.A.w t*s.height t)
def cap := budget*(separation s.p*ceiling)

theorem err_pos (t : ℝ) : 0<s.err t :=
  mul_pos budget_pos (mul_pos (div_pos s.ep (s.wp _)) (s.hp t))

theorem err_le (t : ℝ) : s.err t≤s.cap :=
  mul_le_mul_of_nonneg_left (s.vh_error t) budget_pos.le

theorem error_product (t : ℝ) : s.A.w t*s.err t=budget*s.ε*s.height t := by
  rw [err]
  have v := s.wp t
  field_simp

theorem bound_eps {v y : ℝ} (q : ℝ) (a : |v|≤budget*q) (b : y=s.ε*v) :
    |y|≤budget*s.ε*q := by
  rw [b,abs_mul,abs_of_pos s.ep,mul_comm budget s.ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left a s.ep.le

theorem scaled_error {v y : ℝ} {t : ℝ} (n : ℕ) (a : |v|≤budget*s.height t^(n+1))
    (b : y=s.ε/s.A.w t*v) : |y|≤s.err t*s.height t^n := by
  rw [b,abs_mul,abs_of_pos (div_pos s.ep (s.wp t)),err]
  refine (mul_le_mul_of_nonneg_left a (div_pos s.ep (s.wp t)).le).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

theorem x_error (t : ℝ) : |s.X t-s.A.x t|≤s.err t*s.height t := by
  rw [←abs_neg,neg_sub,X,xBar,sub_sub_cancel,←pow_one (s.height t)]
  exact s.scaled_error 1 (bound.px s t) rfl

theorem y_error (t : ℝ) : |s.Y t-s.A.y t|≤s.err t*s.height t := by
  rw [←abs_neg,neg_sub,Y,yBar,sub_sub_cancel,←pow_one (s.height t)]
  exact s.scaled_error 1 (bound.py s t) rfl

theorem w_error (t : ℝ) : |s.W t-s.A.w t|≤s.A.w t*s.err t := by
  have h := bound.pr s t
  rw [pow_one] at h
  rw [W,wBar,add_sub_cancel_left,s.error_product]
  exact s.bound_eps _ h rfl

theorem ψ_error (t : ℝ) : |s.Ψ t-s.A.ψ t|≤s.err t := by
  rw [Ψ,ψBar,add_sub_cancel_left]
  simpa using! s.scaled_error (v:=bearingP s.A t) (t:=t)
    (y:=s.ε/s.A.w t*bearingP s.A t) 0 (bound.pt s t) rfl

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.err_le
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.x_error
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.w_error
