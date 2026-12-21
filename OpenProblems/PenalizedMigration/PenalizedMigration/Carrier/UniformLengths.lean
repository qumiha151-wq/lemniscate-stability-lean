import PenalizedMigration.Carrier.ScaleBudget

/-! # At fixed free data every sufficiently short length is available uniformly -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

theorem Common.restrict (h : Common R Γ B a X) (d : γ ≤ Γ) : Common R γ B a X :=
  ⟨h.duration,h.allowance,h.simple,h.smooth,
    fun _ i => h.flows _ ⟨i.1,i.2.trans d⟩⟩

theorem Local.every_length (h : Local R v r B a X) (p : 0 < a) :
    ∃ D τ b : ℝ, 0 < D ∧ 0 < τ ∧ 0 < b ∧
      ∀ L : ℝ, 0 < L → ∃ U : ℝ → ℂ,
        length U = L ∧ energy U * L = energy X * length X ∧
        Common (L^4*τ) (D / L^2) B (L*b) U := by
  obtain ⟨D,t,b,d,e,f,k⟩ := h.budget p
  refine ⟨D,t,b,d,e,f,fun L l => k _ L (by positivity) l ?_⟩
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 l.ne')).le

theorem Local.short_lengths (h : Local R v r B a X) (p : 0 < a) (g : 0 ≤ Γ) :
    ∃ L₀ τ b : ℝ, 0 < L₀ ∧ 0 < τ ∧ 0 < b ∧
      ∀ L ∈ Ioc 0 L₀, ∃ U : ℝ → ℂ, length U = L ∧ energy U * L = energy X * length X ∧
        Common (L^4*τ) Γ B (L*b) U := by
  obtain ⟨D,t,b,d,e,f,k⟩ := h.budget p
  refine ⟨Real.sqrt (D/(Γ+1)),t,b,by positivity,e,f,fun L l => k Γ L g l.1 ?_⟩
  have j := pow_le_pow_left₀ l.1.le l.2 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at j
  nlinarith [sq_nonneg L]

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Local.every_length
#print axioms MigrationGeometry.Carrier.Gap.Penalty.Local.short_lengths
