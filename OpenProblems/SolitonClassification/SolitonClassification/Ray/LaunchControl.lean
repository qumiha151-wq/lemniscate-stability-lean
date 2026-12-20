import SolitonClassification.Ray.SegmentTools

/-! # Uniform tangent support and angle control on the initial segment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Launch

variable {S a m : ℝ} (l : Launch S a m) {x : Shot} (u : Near x S m)

include l u

theorem G_lower (s) (p : s ∈ Icc 0 S) : s/2 ≤ x.G s := by
  have w := rises (f := fun r => x.G r - r/2) p.1 (by
    intro t ht
    have z : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans p.2⟩
    have b := mul_le_mul ((u.k t z).trans l.small) ((u.F t z).trans l.small)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at b
    exact ⟨_,(x.dG t).sub ((hasDerivAt_id' t).div_const 2),
      by linarith only [(le_abs_self _).trans b]⟩)
  simpa [x.G0,sub_nonneg] using w

theorem theta_small (s) (p : s ∈ Icc 0 S) : |x.θ s| ≤ m*S := by
  have h := travel (f := x.θ) (C := m) p.1 (fun t ht =>
    ⟨_,x.turn t,u.k t ⟨ht.1,ht.2.trans p.2⟩⟩)
  simpa [x.θ0] using h.trans (mul_le_mul_of_nonneg_left (by simpa using p.2) l.bound.le :
    m*(s-0) ≤ m*S)

theorem F_local (s) (p : s ∈ Icc 0 S) : |x.F s - x.F 0| ≤ (S+1)*s := by
  have d := travel (f := x.F) (C := S+1) p.1 (by
    intro t ht
    have z : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans p.2⟩
    refine ⟨_,x.dF t,?_⟩
    rw [abs_mul,abs_of_nonneg ((div_nonneg ht.1 (by norm_num : (0:ℝ)≤2)).trans (l.G_lower u t z))]
    exact (mul_le_mul ((u.k t z).trans (by linarith [l.small] : m ≤ 1))
      (show x.G t ≤ S+1 by linarith [(abs_le.mp (u.G t z)).2,l.small,z.2])
      ((div_nonneg ht.1 (by norm_num : (0:ℝ)≤2)).trans (l.G_lower u t z)) zero_le_one).trans (by simp))
  simpa using d
end Launch

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Launch.G_lower
#print axioms ClosedSimilarity.Limits.Ray.Launch.F_local
