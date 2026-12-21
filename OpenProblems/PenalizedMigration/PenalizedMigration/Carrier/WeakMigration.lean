import PenalizedMigration.Carrier.ProjectedMinimum

/-! # Weak terminal comparison suffices for the whole penalty interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}
variable {f g k : ℝ → ℝ} {x y H : ℝ}
variable {W : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}

theorem terminal_limit (h : Weak (fun γ => G γ R) Y) (u : ‖v‖ = 1)
    (d : ContDiff ℝ 1 Y) (q : ∀ x, deriv Y x ≠ 0)
    (i : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Physical R γ (G γ)) :
    Tendsto (fun γ => gap v X (G γ R)) (𝓝[≥] 0) (𝓝 (gap v X Y)) := by
  have j : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Function.Periodic (G γ R) (2*π) ∧ ContDiff ℝ 1 (G γ R) := by
    filter_upwards [i] with γ a
    obtain ⟨k,m,_⟩ := a.slices _ (right_mem_Icc.mpr a.pos.le)
    exact ⟨k,m.of_le (by decide)⟩
  exact (h.minimum u d q j).sub_const _

theorem weak_local (d : Evolution freeSpeed R F) (u : ‖v‖ = 1)
    (e : Embedded (F 0)) (b : B * length (F 0) < gap v (F 0) (F R))
    (i : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Physical R γ (G γ) ∧ G γ 0 = F 0)
    (h : Weak (fun γ => G γ R) (F R)) :
    ∃ r a, 0 < a ∧ Local R v r B a (F 0) := by
  have k := right_mem_Icc.mpr d.pos.le
  have t := terminal_limit (X := F 0) h u ((trace d.smooth k).of_le (by decide))
    (d.regular _ k) (i.mono fun _ j => j.1)
  let a := (gap v (F 0) (F R) - B * length (F 0))/3
  have p : 0 < a := div_pos (sub_pos.mpr b) (by norm_num)
  have j : B*length (F 0) + 2*a < gap v (F 0) (F R) := by unfold a; linarith
  refine ⟨top v (F 0) + a,a,p,?_⟩
  filter_upwards [i,t.eventually (lt_mem_nhds j)] with γ z l
  refine ⟨_,z.1,z.2,u,e,(z.1.slices R k).2.1.continuous,lt_add_of_pos_right _ p,?_⟩
  change B*length (F 0) + 2*a < gap v (F 0) (G γ R) at l
  unfold gap at l
  linarith

theorem weak_migration (d : Evolution freeSpeed R F) (u : ‖v‖ = 1)
    (e : Embedded (F 0)) (b : B * length (F 0) < gap v (F 0) (F R))
    (i : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Physical R γ (G γ) ∧ G γ 0 = F 0)
    (h : Weak (fun γ => G γ R) (F R)) (p : 0 ≤ B) (g : 0 ≤ Γ) : Crossing Γ B := by
  obtain ⟨_,_,k,l⟩ := weak_local d u e b i h
  exact l.crossing k p g

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.terminal_limit
#print axioms MigrationGeometry.Carrier.Gap.Penalty.weak_migration
