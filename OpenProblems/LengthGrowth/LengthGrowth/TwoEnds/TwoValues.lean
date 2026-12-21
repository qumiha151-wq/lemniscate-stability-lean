import LengthGrowth.TwoEnds.ArmFeedback

/-! # One scale for pointwise size and relative differences -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


namespace Gauge

variable {d₀ p q j z : ℝ}

structure Pair (d₀ A p q : ℝ) : Prop where
  left : |p| ≤ A
  right : |q| ≤ A
  diff : |p-q| ≤ A * d₀

namespace Pair

theorem nonneg (h : Pair d₀ A p q) : 0 ≤ A := (abs_nonneg _).trans h.left

theorem const (r : 0 ≤ d₀) (e : |p| ≤ A) : Pair d₀ A p p :=
  ⟨e,e,by rw [sub_self,abs_zero]; exact mul_nonneg ((abs_nonneg _).trans e) r⟩

theorem grow (h : Pair d₀ A p q) (r : 0 ≤ d₀) (k : A ≤ B) : Pair d₀ B p q :=
  ⟨h.left.trans k,h.right.trans k,h.diff.trans (mul_le_mul_of_nonneg_right k r)⟩

theorem add (h : Pair d₀ A p q) (k : Pair d₀ B j z) :
    Pair d₀ (A+B) (p+j) (q+z) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left k.left),
    (abs_add_le _ _).trans (add_le_add h.right k.right),?_⟩
  rw [show p+j-(q+z) = (p-q)+(j-z) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.diff k.diff)

theorem neg (h : Pair d₀ A p q) : Pair d₀ A (-p) (-q) := by
  refine ⟨by simpa using h.left,by simpa using h.right,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.diff

theorem mul (h : Pair d₀ A p q) (k : Pair d₀ B j z) :
    Pair d₀ (2*A*B) (p*j) (q*z) := by
  have m : A*B ≤ 2*A*B := by nlinarith [h.nonneg,k.nonneg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left k.left (abs_nonneg _) h.nonneg).trans m
  · rw [abs_mul]
    exact (mul_le_mul h.right k.right (abs_nonneg _) h.nonneg).trans m
  rw [show p*j-q*z = p*(j-z)+(p-q)*z by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.left k.diff (abs_nonneg _) h.nonneg)
    (mul_le_mul h.diff k.right (abs_nonneg _) ((abs_nonneg _).trans h.diff))).trans_eq (by ring)

end Pair
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Pair.mul
