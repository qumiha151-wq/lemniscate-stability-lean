import SolitonClassification.Transverse.ReturnFloor

/-! # A derivative comparison with a decreasing majorant on a closed interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem potential_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a b : ℝ} (j : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d z, HasDerivAt f d t ∧ HasDerivAt g z t ∧ ‖d‖ ≤ -z) :
    ‖f b-f a‖ ≤ g a-g b := by
  have u (t) (i : t ∈ Icc a b) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt g (deriv g t) t ∧ ‖deriv f t‖ ≤ -deriv g t := by
    obtain ⟨d,z,p,q,r⟩ := h t i
    rw [p.deriv,q.deriv]
    exact ⟨p,q,r⟩
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => f t-f a) (a:=a) (b:=b)
    (f' := deriv f) (B := fun t => g a-g t) (B' := fun t => -deriv g t)
    (fun x i => ((u x i).1.sub_const _).continuousAt.continuousWithinAt)
    (fun x i => ((u x (Ico_subset_Icc_self i)).1.sub_const _).hasDerivWithinAt) (by simp)
    (fun x i => ((u x i).2.1.const_sub _).continuousAt.continuousWithinAt)
    (fun x i => ((u x (Ico_subset_Icc_self i)).2.1.const_sub _).hasDerivWithinAt)
    (fun x i => (u x (Ico_subset_Icc_self i)).2.2) (right_mem_Icc.mpr j)

theorem inverse_root_d {t b C m : ℝ} (u : 0 < m) (k : 0 < b+t) :
    HasDerivAt (fun x => 2*C/(m*√(m*(b+x))))
      (-(C/(√(m*(b+t)))^3)) t := by
  have l := (((hasDerivAt_id' t).const_add b).const_mul m).sqrt
    (show m*(b+t) ≠ 0 by positivity)
  apply ((hasDerivAt_const t (2*C)).div (l.const_mul m) (by positivity)).congr_deriv
  field_simp
  ring

theorem inverse_line_d {t b C m : ℝ} (u : 0 < m) (k : 0 < b+t) :
    HasDerivAt (fun x => C/(m*(m*(b+x))))
      (-(C/(m*(b+t))^2)) t := by
  have l := ((hasDerivAt_id' t).const_add b).const_mul m
  apply ((hasDerivAt_const t C).div (l.const_mul m) (by positivity)).congr_deriv
  field_simp
  ring

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.potential_bound
#print axioms ClosedSimilarity.Limits.Ray.inverse_root_d
#print axioms ClosedSimilarity.Limits.Ray.inverse_line_d
