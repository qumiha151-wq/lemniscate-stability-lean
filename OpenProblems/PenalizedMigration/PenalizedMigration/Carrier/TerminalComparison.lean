import PenalizedMigration.Carrier.UniformLengths

/-! # How endpoint comparison after arbitrary changes of parameter supplies the local hypothesis -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

theorem from_relabel {G : ℝ → ℝ → ℝ → ℂ} {u : ℝ → ℝ → ℝ}
    (t : Function.Periodic Y (2*π))
    (d : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Physical R γ (G γ) ∧ G γ 0 = X)
    (m : ∀ ε > 0, ∀ᶠ γ : ℝ in 𝓝[≥] 0,
      ∀ x ∈ cell, dist (G γ R x) (Y (u γ x)) ≤ ε) : Approximation R X Y := by
  intro ε p
  filter_upwards [d,m ε p] with γ h j
  refine ⟨_,h.1,h.2,fun x e => ?_⟩
  obtain ⟨y,q,b⟩ := t.exists_mem_Ico period_pos (u γ x) 0
  rw [zero_add] at q
  exact ⟨y,Ico_subset_Icc_self q,by rw [← b]; exact j x e⟩

theorem from_continuity {G : ℝ → ℝ → ℝ → ℂ}
    (d : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Physical R γ (G γ) ∧ G γ 0 = X)
    (m : Continuous (fun z : ℝ × ℝ => G z.1 R z.2)) :
    Approximation R X (G 0 R) := by
  intro ε p
  have j := nearby (F := fun γ => G γ R) m 0 p
  filter_upwards [d,j.filter_mono nhdsWithin_le_nhds] with γ h q
  exact ⟨_,h.1,h.2,q⟩

theorem approx_interval (u : ‖v‖ = 1) (e : Embedded X) (d : Continuous Y)
    (b : B * length X < gap v X Y) (h : Approximation R X Y) (g : 0 ≤ Γ) :
    ∃ L₀ τ m : ℝ, 0 < L₀ ∧ 0 < τ ∧ 0 < m ∧
      ∀ L ∈ Ioc 0 L₀, ∃ U : ℝ → ℂ, length U = L ∧ energy U * L = energy X * length X ∧
        Common (L^4*τ) Γ B (L*m) U := by
  obtain ⟨_,_,p,j⟩ := from_gap u e d b h
  exact j.short_lengths p g

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.from_relabel
#print axioms MigrationGeometry.Carrier.Gap.Penalty.approx_interval
