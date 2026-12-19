import SolitonClassification.Limits.AllShortCurves

/-! # Uniform first-order control even when the extremizing phases move -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem uniform_composition {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Wave} {g : ℝ × ℝ × ℝ → E}
    (i : DifferentiableAt ℝ f 0) (j : f 0=1) (a : DifferentiableAt ℝ g (0,1,1)) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x y : ℝ,
      ‖g (t,atPhase (f t) x,atPhase (f t) y)-g (0,1,1)‖≤K*|t| := by
  obtain ⟨A,b,h⟩ := i.isBigO_sub.exists_pos
  obtain ⟨B,c,l⟩ := a.isBigO_sub.exists_pos
  let D := max 1 A
  have d : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε,p,u⟩ := Metric.eventually_nhds_iff.mp l.bound
  refine ⟨B*D,mul_pos c d,?_⟩
  filter_upwards [h.bound,Metric.ball_mem_nhds (0:ℝ) (div_pos p d)] with t k w
  intro x y
  rw [j,sub_zero,Real.norm_eq_abs] at k
  have v (s : ℝ) : ‖atPhase (f t) s-1‖≤D*|t| := by
    exact (at_bound (f t-1) s).trans (k.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (abs_nonneg _)))
  have q : ‖(t,atPhase (f t) x,atPhase (f t) y)-((0,1,1) : ℝ × ℝ × ℝ)‖≤D*|t| := by
    rw [Prod.mk_sub_mk,Prod.mk_sub_mk,Prod.norm_def,Prod.norm_def,sub_zero,Real.norm_eq_abs]
    exact max_le (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)) (max_le (v _) (v _))
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ d,mul_comm] at w
  rw [mul_assoc]
  exact (u (by rw [dist_eq_norm];exact q.trans_lt w)).trans (mul_le_mul_of_nonneg_left q c.le)

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.uniform_composition
