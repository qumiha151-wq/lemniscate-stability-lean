import SolitonClassification.Limits.IntegralBounds

/-! # Ellipse length and energy, with multiplicity retained -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem elliptic_unit : γ*(1/omega0*(8/3))=2*minEnergy := by
  rw [minEnergy,←cross_duration,halfTime]
  ring

theorem EllipseMoments.bounds {Y W : ℝ → ℂ} {L : ℝ} {q : ℕ}
    (m : EllipseMoments Y W L q) (a : Ellipse Y W) :
    q*(4*halfTime)≤L ∧ q*(2*minEnergy)≤mass W L ∧
    mass W L-q*(2*minEnergy) ≤ 3*γ*(L-q*(4*halfTime)) := by
  obtain ⟨i,j,k⟩ := ellipse_integral_bounds (Ioc_subset_Icc_self a.ratio_bounds)
  have b := div_nonneg (Nat.cast_nonneg (α:=ℝ) q) omega0_pos.le
  have d := mul_nonneg γ_pos.le b
  rw [m.energy,m.length,halfTime,←elliptic_unit]
  rw [show (q:ℝ)/omega0=(q:ℝ)*(1/omega0) by ring] at b d ⊢
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left i b]
  · linarith [mul_le_mul_of_nonneg_left j d]
  · linarith [mul_le_mul_of_nonneg_left k d]

theorem ClosedTrace.ellipse_cost {Y W : ℝ → ℂ} {L : ℝ}
    (g : ClosedTrace Y W L) (a : Ellipse Y W) :
    2*minEnergy≤mass W L ∧ mass W L≤2*minEnergy+3*γ*(L-4*halfTime) := by
  obtain ⟨q,m⟩ := g.ellipse_moments a
  obtain ⟨_,i,j⟩ := m.bounds a
  have h : 1≤(q:ℝ) := by exact_mod_cast m.positive
  have v := mul_le_mul_of_nonneg_right h minEnergy_pos.le
  have w := mul_le_mul_of_nonneg_right h D_pos.le
  have r := congrArg (fun x : ℝ => (q:ℝ)*x) cross_duration
  unfold minEnergy at *
  constructor <;> linarith [cross_duration]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.EllipseMoments.bounds
#print axioms ClosedSimilarity.Limits.ClosedTrace.ellipse_cost
