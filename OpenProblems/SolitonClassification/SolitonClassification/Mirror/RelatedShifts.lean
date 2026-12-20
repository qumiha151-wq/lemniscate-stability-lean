import SolitonClassification.Mirror.MarkedGenerators

/-! # A similarity sends the second origin to one of two curvature centers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def Rates (p q : Journey) (s r δ : ℝ) := ∀ t, q.k t=r*(δ*p.k (s+r*t))

namespace Rates
variable {p q : Journey} {s r δ : ℝ} (u : r≠0) (d : δ≠0) (h : Rates p q s r δ)
include h u d

theorem transfer {t x : ℝ} (e : q.k t=q.k x) :
    p.k (s+r*t)=p.k (s+r*x) := by
  rw [h,h] at e
  exact mul_left_cancel₀ d (mul_left_cancel₀ u e)

theorem center : EvenAt p.k s := by
  intro x
  have e := h.transfer u d (k_even q (x/r))
  rw [mul_neg,mul_div_cancel₀ _ u,←sub_eq_add_neg] at e
  exact e

theorem translate : Function.Periodic p.k (r*q.length) := by
  intro x
  have e := h.transfer u d (q.k_step ((x-s)/r))
  rw [mul_add,mul_div_cancel₀ _ u,←add_assoc,add_sub_cancel] at e
  exact e

end Rates

theorem integer_drift {g : ℝ → ℝ} {L β : ℝ} (h : Advances g L β) (m : ℤ) (t : ℝ) :
    g (t+m*L)=g t+m*β := by
  rcases le_total 0 m with b|b
  · rw [←Int.toNat_of_nonneg b,Int.cast_natCast]
    exact repeat_angle h _ _
  let n := (-m).toNat
  have b : (m:ℝ)= -(n:ℝ) := by
    unfold n
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr b),Int.cast_neg,neg_neg]
  have v := repeat_angle h n (t+ -(n*L))
  rw [add_assoc,neg_add_cancel,add_zero] at v
  rw [b,neg_mul,neg_mul,←sub_eq_add_neg (g t),eq_sub_iff_add_eq]
  exact v.symm

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.center
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Rates.translate
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.integer_drift
