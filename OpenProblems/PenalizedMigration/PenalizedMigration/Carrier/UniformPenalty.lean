import PenalizedMigration.Carrier.TerminalComparison

/-! # One smooth embedded start and one observation time for a whole bounded interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

def Crossing (Γ B : ℝ) :=
  ∃ T a : ℝ, ∃ U : ℝ → ℂ, 0 < T ∧ 0 < a ∧ ContDiff ℝ ∞ U ∧
    Function.Periodic U (2*π) ∧ (∀ x, deriv U x ≠ 0) ∧ InjOn U (Ico 0 (2*π)) ∧
    ∀ γ ∈ Icc 0 Γ, ∃ G : ℝ → ℝ → ℂ,
      Physical T γ G ∧ G 0 = U ∧ B * length U + a < gap (-Complex.I) U (G T) ∧
      ∀ x, 0 < (U x).im ∧ (G T x).im < -(B * length U + a) ∧ (G T x).im < 0

theorem Common.crossing (h : Common R Γ B a X) (p : 0 ≤ B) : Crossing Γ B :=
  ⟨R,a,X,h.duration,h.allowance,h.smooth,h.simple.per,h.simple.regular,
    by simpa only [zero_add] using h.simple.simple 0,fun _ j => h.result p j⟩

theorem Local.crossing (h : Local R v r B a X) (p : 0 < a) (q : 0 ≤ B) (g : 0 ≤ Γ) :
    Crossing Γ B := by
  obtain ⟨L,_,_,l,_,_,b⟩ := h.short_lengths p g
  obtain ⟨_,_,_,t⟩ := b L ⟨l,le_rfl⟩
  exact t.crossing q

theorem uniform_penalty (d : Evolution freeSpeed R F) (u : ‖v‖ = 1)
    (e : Embedded (F 0)) (b : B * length (F 0) < gap v (F 0) (F R))
    (h : Approximation R (F 0) (F R)) (p : 0 ≤ B) (g : 0 ≤ Γ) : Crossing Γ B := by
  have c := (trace d.smooth (right_mem_Icc.mpr d.pos.le)).continuous
  obtain ⟨_,_,k,l⟩ := from_gap u e c b h
  exact l.crossing k p g

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Common.crossing
#print axioms MigrationGeometry.Carrier.Gap.Penalty.uniform_penalty
