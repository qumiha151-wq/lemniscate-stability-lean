import SolitonClassification.Sheets.SecantTest

/-! # Transfer derivative inequalities to ordinary and degenerate secants -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

variable {F : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}

theorem rate_point (d : Differentiable ℝ F) (c : Convex ℝ I)
    (u : a∈I) (v : b∈I) : ∃ s∈I, rate F a b=deriv F s := by
  have e (x y : ℝ) (i : x<y) (j : x∈I) (k : y∈I) :
      ∃ s∈I, rate F x y=deriv F s := by
    obtain ⟨s,h,z⟩ := exists_hasDerivAt_eq_slope F (deriv F) i
      d.continuous.continuousOn (fun t _ => (d t).hasDerivAt)
    exact ⟨s,c.ordConnected.out j k (Ioo_subset_Icc_self h),by rw [rate,if_neg i.ne,z]⟩
  rcases lt_trichotomy a b with i|rfl|i
  · exact e a b i u v
  · exact ⟨a,u,rate_self ..⟩
  · rw [rate_symm]
    exact e b a i v u

theorem rate_sub (d : Differentiable ℝ F) (Q : ℝ → ℝ) (h : Differentiable ℝ Q)
    (x y : ℝ) : rate (fun t => F t-Q t) x y=rate F x y-rate Q x y := by
  by_cases i : x=y
  · rw [i,rate_self,rate_self,rate_self]
    exact ((d y).hasDerivAt.sub (h y).hasDerivAt).deriv
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm i))
  rw [sub_mul,rate_mul,rate_mul,rate_mul]
  ring

def cubic (c k t : ℝ) := 2*c*t^3-k*t

theorem cubic_d (c k t : ℝ) : HasDerivAt (cubic c k) (6*c*t^2-k) t := by
  apply (((hasDerivAt_pow 3 t).const_mul (2*c)).sub
    ((hasDerivAt_id' t).const_mul k)).congr_deriv
  norm_num;ring

theorem cubic_rate (c k x y : ℝ) :
    rate (cubic c k) x y=2*c*(x^2+x*y+y^2)-k := by
  by_cases h : x=y
  · rw [h,rate_self,(cubic_d ..).deriv];ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  rw [rate_mul];unfold cubic;ring

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.rate_point
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.cubic_rate
