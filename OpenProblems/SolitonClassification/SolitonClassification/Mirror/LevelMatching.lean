import SolitonClassification.Mirror.SimilarMarks

/-! # Separation of the two normalized axis levels within one common tolerance -/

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

def margin := (1-target^2)/3

theorem margin_pos : 0<margin := div_pos (sub_pos.mpr target_sq) (by norm_num)

theorem Axis.next {a : ℝ} (u : Axis a) (n : ℕ) : Axis (axisValue n a) := by
  rw [axisValue];split
  · exact u
  rw [one_div];exact u.swap

theorem equal_axis {ε a b x : ℝ} (h : Axis a) (k : Axis b) (d : ε≤margin)
    (u : |x-level a|<ε) (v : |x-level b|<ε) : a=b := by
  rw [margin] at d
  rcases axes.mp h with rfl|rfl <;> rcases axes.mp k with rfl|rfl
  · rfl
  · rw [level_high] at u;rw [level_low] at v
    linarith [(abs_lt.mp u).1,(abs_lt.mp v).2,target_sq]
  · rw [level_high] at v;rw [level_low] at u
    linarith [(abs_lt.mp u).2,(abs_lt.mp v).1,target_sq]
  rfl

theorem sign_product {σ τ : ℝ} (h : Sign σ) (k : Sign τ) : Sign (σ*τ) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num [Sign]

theorem power_sign (j : ℕ) : Sign ((-1:ℝ)^j) := by
  rcases Nat.even_or_odd j with i|i
  · exact .inl i.neg_one_pow
  exact .inr i.neg_one_pow

theorem equal_sign {σ τ k : ℝ} (h : Sign σ) (i : Sign τ)
    (a : 0<σ*k) (b : 0<τ*k) : σ=τ := by
  rcases h with rfl|rfl <;> rcases i with rfl|rfl <;> first | rfl | linarith

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.equal_axis
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.equal_sign
