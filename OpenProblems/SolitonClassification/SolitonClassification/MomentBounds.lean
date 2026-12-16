import SolitonClassification.MomentRate

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {f g : ℝ → ℝ} {K : ℝ}

theorem bounded_period (c : Continuous f) (p : Function.Periodic f 1) :
    ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨M,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) c.continuousOn
  refine ⟨M,fun t => ?_⟩
  obtain ⟨r,hr,e⟩ := p.exists_mem_Ico₀ zero_lt_one t
  rw [e,←Real.norm_eq_abs]
  exact h r ⟨hr.1,hr.2.le⟩

theorem periodic_rate (p : Function.Periodic f 1)
    (d : ∀ t, HasDerivAt f (g t) t) : Function.Periodic g 1 := by
  intro t
  have a := (d (t+1)).comp t ((hasDerivAt_id' t).add_const 1)
  have e : (f ∘ fun x => x+1) = f := funext p
  change HasDerivAt (f ∘ fun x => x+1) (g (t+1)*1) t at a
  rw [e,mul_one] at a
  exact a.unique (d t)

theorem between_value (d : ∀ t, HasDerivAt f (g t) t) (s t : ℝ) :
    ∃ u, |u-s| ≤ |t-s| ∧ f t-f s = (t-s)*g u := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g h c.continuousOn (fun a _ => d a)
    refine ⟨u,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr hu.1),abs_of_pos (sub_pos.mpr h)]
      linarith [hu.2]
    · rw [mul_comm,←(eq_div_iff (sub_pos.mpr h).ne').mp e]
  · subst t
    exact ⟨s,le_rfl,by simp⟩
  · obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g h c.continuousOn (fun a _ => d a)
    refine ⟨u,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hu.2),abs_of_neg (sub_neg.mpr h)]
      linarith [hu.1]
    · linarith [(eq_div_iff (sub_pos.mpr h).ne').mp e]

theorem diff_control (d : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ r, |g r| ≤ K) (s t : ℝ) : |f t-f s| ≤ K*|t-s| := by
  obtain ⟨u,_,e⟩ := between_value d s t
  rw [e,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h u) (abs_nonneg _)

theorem quadratic_control (d : ∀ t, HasDerivAt f (g t) t)
    (hp : 0 ≤ K) (b : ∀ x y, |g y-g x| ≤ K*|y-x|) (s t : ℝ) :
    |f t - f s - (t-s)*g s| ≤ K*(t-s)^2 := by
  obtain ⟨u,hu,e⟩ := between_value d s t
  rw [e,←mul_sub,abs_mul,mul_comm,←sq_abs (t-s),sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((b s u).trans (mul_le_mul_of_nonneg_left hu hp)) (abs_nonneg _)

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.bounded_period
#print axioms ClosedSimilarity.ShapeMoments.diff_control
#print axioms ClosedSimilarity.ShapeMoments.quadratic_control
