import SolitonClassification.Ray.RealHeading

/-! # Choosing the real branch at the first end of the transition -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem beta_bound : |z.β| ≤ 31*q := by
  have p := z.pos
  exact z.small _ ⟨by positivity,pow_le_pow_left₀ (by positivity) (by linarith) 3⟩

theorem start_v : 0 < z.motion.v 0 := by
  have m := z.passage.mark
  have a := (m.inlet m.tip).b.1
  have r := z.pos
  have t : 0 < z.x.v (z.R^3) := by
    have w : 0 < q := m.positive
    have p : 0 < z.x.v (z.R^3)/z.R^2 := lt_of_lt_of_le (by positivity) a
    simpa using (lt_div_iff₀ (by positivity : 0 < z.R^2)).mp p
  apply div_pos _ (z.turn_pos (left_mem_Icc.mpr (by have := z.passage.width.pos; positivity)))
  simp only [motion,time,add_zero,mul_one]
  exact div_pos t (by positivity)

theorem initial : z.heading 0 - z.β ∈ Ioo 0 (2*π) := by
  have j := z.passage.width.pos
  have i : (0:ℝ) ∈ Icc 0 (c/4) := left_mem_Icc.mpr (by positivity)
  have b := z.turn_gap i
  rw [← z.spin_heading (z.turn_pos i)] at b
  have d : 1/2 < |z.heading 0 - z.β| :=
    b.trans_le (unit_dist (z.heading 0) z.β)
  have o := z.small (z.R^3) (right_mem_Icc.mpr (pow_nonneg z.pos.le 3))
  have u := arcsin_nonneg.mpr z.start_v.le
  have v := arcsin_le_pi_div_two (z.motion.v 0)
  have a := abs_le.mp z.beta_bound
  have e := abs_le.mp o
  have t := z.passage.mark.size
  simp only [heading,time,add_zero,mul_one] at d ⊢
  constructor
  · rcases lt_abs.mp d with k | k <;> linarith
  · linarith [pi_gt_three]

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.initial
#print axioms ClosedSimilarity.Limits.Ray.Run.start_v
