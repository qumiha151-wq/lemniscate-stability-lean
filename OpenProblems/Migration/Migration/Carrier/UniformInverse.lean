import Migration.Carrier.OrthogonalBound

/-! # A pointwise estimate for every orthogonal periodic field -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}


theorem period_J (q : Function.Periodic V.v (2*π)) : Function.Periodic V.J (2*π) := by
  have u := periodic_d V.dv q
  have w := periodic_d V.du u
  have z := periodic_d V.dw w
  have r := periodic_d V.dz z
  intro s
  simp only [J,k_period s,p_period s,q s,u s,w s,r s]

structure Centered (V : Jet) : Prop where
  per : Function.Periodic V.v (2*π)
  orth : Balanced V.v

theorem inverse_J (h : V.Centered) : inverse V.J = V.v := by
  obtain ⟨U,d,j,b,e⟩ := inverse_solves V.cJ (V.period_J h.per) (V.balanced h.per)
  exact d.symm.trans (unique_balanced j h.per e b h.orth)

theorem uniform_inverse :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Jet, V.Centered → ∀ s, |V.v s| ≤ C * area (2*π) V.J := by
  obtain ⟨C,p,d⟩ := inverse_estimate
  refine ⟨C,p,fun V h s => ?_⟩
  obtain ⟨t,u,e⟩ := h.per.exists_mem_Ico period_pos s 0
  rw [zero_add] at u
  rw [e,← V.inverse_J h]
  exact d V.J V.cJ t (Ico_subset_Icc_self u)

theorem real_periodic_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Jet, V.Centered → V.v ≠ 0 →
      ∀ μ : ℝ, (∀ s, V.J s = μ * V.v s) → δ ≤ |μ| := by
  obtain ⟨C,p,h⟩ := uniform_inverse
  refine ⟨(2*π*C)⁻¹,by positivity,?_⟩
  intro W q n μ e
  have r : 0 < area (2*π) W.J := by
    by_contra! m
    apply n
    funext s
    exact abs_nonpos_iff.mp ((h W q s).trans (mul_nonpos_of_nonneg_of_nonpos p.le m))
  have t := area_le_const W.cJ period_pos.le
    (K := |μ| * (C * area (2*π) W.J)) fun s _ => by
      rw [e,abs_mul]; exact mul_le_mul_of_nonneg_left (h W q s) (abs_nonneg _)
  rw [inv_le_iff_one_le_mul₀ (mul_pos period_pos p)]
  apply le_of_mul_le_mul_right _ r
  linarith

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.uniform_inverse
#print axioms MigrationGeometry.Carrier.Jet.real_periodic_gap
