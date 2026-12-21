import Migration.Carrier.BlochEstimate

/-! # A uniform spectral gap without a compactness argument -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {F H : ℝ → ℂ} {μ z : ℂ} {s : ℝ} {V W : Jet}

namespace Jet

theorem max_norm (c : Continuous F) (n : F ≠ 0) (q : Quasi μ F) (h : ‖μ‖ = 1) :
    ∃ s ∈ Icc 0 (2*π), 0 < ‖F s‖ ∧ ∀ t, ‖F t‖ ≤ ‖F s‖ := by
  have p : Function.Periodic (fun s => ‖F s‖) (2*π) := fun s => by
    simp only [q s,norm_mul,h,one_mul]
  obtain ⟨s,u,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr period_pos.le) c.norm.continuousOn
  have b (t : ℝ) : ‖F t‖ ≤ ‖F s‖ := by
    obtain ⟨x,r,e⟩ := p.exists_mem_Ico period_pos t 0
    rw [zero_add] at r
    exact e.trans_le (m (Ico_subset_Icc_self r))
  refine ⟨s,u,?_,b⟩
  by_contra! k
  exact n (funext (fun t => norm_le_zero_iff.mp ((b t).trans k)))

theorem eigen_area {L : ℝ} (l : 0 < L) (m : ∀ t, ‖value V W t‖ ≤ ‖value V W s‖)
    (e : ∀ t, image V W t = z * value V W t) :
    area L V.J + area L W.J ≤ 2 * L * (‖z‖ * ‖value V W s‖) := by
  have d (t : ℝ) : ‖image V W t‖ ≤ ‖z‖ * ‖value V W s‖ := by
    rw [e,norm_mul]; exact mul_le_mul_of_nonneg_left (m t) (norm_nonneg _)
  have a := area_le_const V.cJ l.le (fun t _ => (Complex.abs_re_le_norm _).trans (d t))
  have b := area_le_const W.cJ l.le (fun t _ => (Complex.abs_im_le_norm _).trans (d t))
  linarith

theorem bloch_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ V W : Jet, ∀ μ z : ℂ, ‖μ‖ = 1 →
    Quasi μ (value V W) → value V W ≠ 0 → (∀ t, image V W t = z * value V W t) →
    δ * ‖μ-1‖^2 ≤ ‖z‖ := by
  obtain ⟨C,p,d⟩ := bloch_estimate
  refine ⟨(C*(2*(6*π)))⁻¹,by positivity,?_⟩
  intro V W μ z h q n e
  obtain ⟨s,u,g,m⟩ := max_norm (value_cont V W) n q h
  have k := (d V W μ q s u).trans
    (mul_le_mul_of_nonneg_left (eigen_area (by positivity) m e) p.le)
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ g
  linarith

theorem periodic_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ V W : Jet, ∀ z : ℂ, V.Centered → W.Centered →
    value V W ≠ 0 → (∀ t, image V W t = z * value V W t) → δ ≤ ‖z‖ := by
  obtain ⟨C,p,d⟩ := periodic_estimate
  refine ⟨(C*(2*(2*π)))⁻¹,by positivity,?_⟩
  intro V W z h j n e
  have q : Quasi 1 (value V W) := fun s => by simp only [value,pairC,h.per s,j.per s,one_mul]
  obtain ⟨s,_,g,m⟩ := max_norm (value_cont V W) n q norm_one
  have k := (d V W h j s).trans
    (mul_le_mul_of_nonneg_left (eigen_area period_pos m e) p.le)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  apply le_of_mul_le_mul_right _ g
  linarith

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.bloch_gap
#print axioms MigrationGeometry.Carrier.Jet.periodic_gap
