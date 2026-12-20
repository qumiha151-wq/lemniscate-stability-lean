import SolitonClassification.Transverse.ReadHeight

/-! # A bounded scaled area uniformly down to the reflection layer -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

theorem root_norm (i : t ∈ Icc 0 rightTime) : ‖p.rootVector t‖ = p.flow.r t/2 := by
  rw [p.root_form i,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (p.flow.r_pos (p.live i)),p.flow.e_unit (p.live i)]
  simp

theorem cross_start : |p.scaledCross 0| ≤ 2 := by
  have r := p.z.pos
  have i : (0:ℝ) ∈ Icc 0 rightTime := left_mem_Icc.mpr right_pos.le
  have u : p.flow.r 0 ≤ 2/p.z.R^2 := by
    apply (sq_le_sq₀ (p.flow.r_pos (p.live i)).le (by positivity)).mp
    rw [p.flow.r_sq]
    exact (mul_le_mul_of_nonneg_left p.z.baseW (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by field_simp)
  have a := (Complex.abs_im_le_norm (conj (p.rootVector 0) * p.flow.Y 0))
  rw [norm_mul,RCLike.norm_conj,p.root_norm i] at a
  have b := a.trans (mul_le_mul (div_le_div_of_nonneg_right u (by norm_num : (0:ℝ) ≤ 2))
    p.z.origin.point (norm_nonneg _) (by positivity))
  rw [scaledCross,cross,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by field_simp)

theorem bounded_cross {C : ℝ} (a : UniformCost C) (k : p.Floor) (i : t ∈ Icc 0 rightTime) :
    |p.scaledCross t| ≤ crossCost c C + 2 := by
  have d : p.innerTime 0 = 0 := zero_div _
  have g := p.matching a k (le_refl 0) (d.trans_le i.1) i.2
  rw [d,add_zero,div_one] at g
  have y := abs_add_le (p.scaledCross t - p.scaledCross 0) (p.scaledCross 0)
  rw [sub_add_cancel] at y
  exact y.trans (add_le_add g p.cross_start)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.bounded_cross
