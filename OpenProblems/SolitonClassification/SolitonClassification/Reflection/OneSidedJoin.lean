import SolitonClassification.Reflection.ReflectionLift

/-! # A derivative across a reflection point from the half-interval equations -/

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

namespace Glue

variable {f g D : ℝ → ℝ} {a c : ℝ}

theorem join {x d : ℝ} {y s : Set ℝ} (h : x∈y ∪ s) (u : IsClosed y) (v : IsClosed s)
    (i : x∈y → HasDerivWithinAt g d y x)
    (j : x∈s → HasDerivWithinAt g d s x) :
    HasDerivWithinAt g d (y ∪ s) x := by
  by_cases k : x∈y
  · by_cases l : x∈s
    · exact (i k).union (j l)
    apply (i k).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (v.isOpen_compl.mem_nhds l),
      self_mem_nhdsWithin] with t m n
    exact n.resolve_right m
  apply (j (h.resolve_left k)).mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (u.isOpen_compl.mem_nhds k),
    self_mem_nhdsWithin] with t m n
  exact n.resolve_left m

theorem reflect_derivative (m : Matches g f a c)
    (p : ∀ x∈Icc (0:ℝ) 1, HasDerivWithinAt f (D x) (Icc 0 1) x)
    (w : ∀ x∈Icc (0:ℝ) 1, D (-x)= -a*D x) :
    ∀ x∈Icc (-1:ℝ) 1, HasDerivWithinAt g (D x) (Icc (-1) 1) x := by
  rw [←Icc_union_Icc_eq_Icc (show (-1:ℝ)≤0 by norm_num) zero_le_one]
  intro x h
  apply join h isClosed_Icc isClosed_Icc
  · intro l
    have e : MapsTo (fun t : ℝ => -t) (Icc (-1:ℝ) 0) (Icc 0 1) :=
      fun t y => ⟨by linarith [y.2],by linarith [y.1]⟩
    have v := ((p (-x) (e l)).comp x (hasDerivAt_id' x).neg.hasDerivWithinAt e).const_mul a
    have b : ∀ t∈Icc (-1:ℝ) 0, g t=a*f (-t) := by
      intro t i
      simpa only [neg_neg] using m.parity (-t) (e i)
    have r := w (-x) (e l)
    rw [neg_neg] at r
    rw [r,show -a*D (-x)=a*(D (-x)* -1) by ring]
    exact v.congr b (b _ l)
  intro k
  exact (p _ k).congr (fun _ l => m.agrees l) (m.agrees k)

end Glue

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Glue.reflect_derivative
