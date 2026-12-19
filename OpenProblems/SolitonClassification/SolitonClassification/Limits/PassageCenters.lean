import SolitonClassification.Limits.RadialLimit

/-! # The canonical clock and the unique center of each traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- Each traversal is indexed by its unique passage through the center. -/
def centers (Y W : ℝ → ℂ) := {c | Y c=0 ∧ 0<‖W c‖}
def halfSpan (W : ℝ → ℂ) (c : ℝ) := radius W c/omega0
def leftEnd (W : ℝ → ℂ) (c : ℝ) := c-halfSpan W c
def rightEnd (W : ℝ → ℂ) (c : ℝ) := c+halfSpan W c
def amplitude (W : ℝ → ℂ) (c : ℝ) := γ*halfSpan W c

structure Chain (Y W : ℝ → ℂ) : Prop extends FullTrace Y W where
  origin : Y 0=0

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem center : 0 ∈ centers Y W := ⟨a.origin,a.peak_pos⟩

theorem through (h : 0<‖W s‖) : ∃! c, c ∈ spanAt W s ∧ c ∈ centers Y W := by
  obtain ⟨c,r,j,g,f⟩ := a.diameter a.origin h
  have m : c∈spanAt W s := by rw [g];exact ⟨by linarith,by linarith⟩
  refine ⟨c,⟨m,?_,active m⟩,fun y hy => ?_⟩
  · rw [(f c (Ioo_subset_Icc_self (g ▸ m))).1];simp
  · have k := (f y (Ioo_subset_Icc_self (g ▸ hy.1))).1
    rw [hy.2.1,eq_comm,mul_eq_zero,Complex.ofReal_eq_zero,mul_eq_zero] at k
    have i : axis W s≠0 := by rw [←norm_pos_iff,axis_unit h];norm_num
    exact sub_eq_zero.mp ((k.resolve_right i).resolve_left γ_pos.ne')

omit a in
theorem positive (h : c ∈ centers Y W) : 0<halfSpan W c :=
  div_pos (radius_pos h.2) omega0_pos

theorem short (c : ℝ) : halfSpan W c ≤ halfTime :=
  div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr (a.cap c)) omega0_pos.le

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.through
#print axioms ClosedSimilarity.Limits.Chain.short
