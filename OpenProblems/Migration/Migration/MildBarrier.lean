import Migration.KernelFinal

noncomputable section
open Set
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
set_option backward.isDefEq.respectTransparency false

/-- Project onto the fixed endpoint displacement. Only the interior needs
derivatives, so the two endpoints may be singular times. -/
theorem segment_bound {a b : ℝ} (hab : a ≤ b) {u du : ℝ → ℂ} {P dP : ℝ → ℝ}
    (cu : ContinuousOn u (Icc a b)) (cp : ContinuousOn P (Icc a b))
    (hu : ∀ s ∈ Ioo a b, HasDerivAt u (du s) s)
    (hp : ∀ s ∈ Ioo a b, HasDerivAt P (dP s) s)
    (cost : ∀ s ∈ Ioo a b, ‖du s‖ ≤ dP s) :
    ‖u b-u a‖ ≤ P b-P a := by
  let w := u b-u a
  let F := fun x => P x - (conj w * u x).re / ‖w‖
  have cf : ContinuousOn F (Icc a b) :=
    cp.sub ((Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul cu)).div_const _)
  have df (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt F (dP x - (conj w * du x).re / ‖w‖) x :=
    (hp x hx).sub ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hu x hx).const_mul (conj w))).div_const _)
  have inc : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cf
    · rw [interior_Icc]
      exact fun x hx => (df x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(df x hx).deriv, sub_nonneg]
    apply le_trans _ (cost x hx)
    by_cases hw : w = 0
    · simp [hw]
    apply (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_eq
      (by rw [norm_mul, Complex.norm_conj, mul_comm])
  have eq : (conj w * u b).re / ‖w‖ - (conj w * u a).re / ‖w‖ = ‖w‖ := by
    rw [← sub_div, ← Complex.sub_re, ← mul_sub]
    change (conj w * w).re / ‖w‖ = ‖w‖
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    by_cases hw : w = 0
    · simp [hw]
    exact (div_eq_iff (norm_ne_zero_iff.mpr hw)).mpr (sq _)
  have le := inc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only [F] at le
  change ‖w‖ ≤ _
  linarith only [le,eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.segment_bound
