import SolitonClassification.Reflection.DistinctTwins

/-! # Reduced fractions on both sides of a half-turn with odd denominators -/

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

namespace Axes

def OddTurn (α : ℝ) (m n : ℕ) := RationalTurn α m n ∧ (n=2*m+1 ∨ 2*m=n+1)

theorem copies_bound {d : ℝ} (i : d<0) :
    ∀ᶠ j : ℕ in atTop, j≤copies d j := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*(-d))),eventually_ge_atTop 1] with j h k
  have w : 2*(j:ℝ)≤(j:ℝ)^2/(-d) := by
    rw [le_div_iff₀ (neg_pos.mpr i)]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j)]
  have l : (1:ℝ)≤j := by exact_mod_cast k
  suffices (j:ℝ)≤copies d j by exact_mod_cast this
  linarith [(abs_le.mp (nearest i j)).1]

theorem odd_grid {d : ℝ} (i : d<0) :
    ∀ᶠ j : ℕ in atTop, j≤copies d j ∧
      OddTurn (π*(1+rationalLevel d j/(j:ℝ)^2)) (turns d j) (copies d j) ∧
      OddTurn (π*(1+(-rationalLevel d j)/(j:ℝ)^2)) (turns d j+1) (copies d j) := by
  filter_upwards [copies_bound i,(turns_large i).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with j v k n
  refine ⟨v,⟨⟨k,copies_pos _ _,coprime _ _,?_⟩,.inl rfl⟩,
    ⟨Nat.succ_pos _,copies_pos _ _,?_,?_⟩,.inr (by unfold copies;omega)⟩
  · rw [rationalLevel,copies];push_cast;field_simp;ring
  · rw [show copies d j=turns d j+(turns d j+1) by unfold copies;omega,
      Nat.coprime_add_self_right]
    simp
  rw [rationalLevel,copies];push_cast;field_simp;ring

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.odd_grid
