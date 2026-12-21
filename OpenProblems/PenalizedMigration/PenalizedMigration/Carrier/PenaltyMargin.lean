import PenalizedMigration.Carrier.PenaltyEquation

/-! # Only terminal one-sided convergence is needed from the comparison theorem -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}

/-- The comparison need give no common choice of parametrization or solution map. -/
def Approximation (R : ℝ) (X Y : ℝ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ γ : ℝ in 𝓝[≥] 0,
    ∃ G : ℝ → ℝ → ℂ, Physical R γ G ∧ G 0 = X ∧ Near (G R) Y ε

/-- Allow a whole family of flows chosen independently for each coefficient. -/
def Local (R : ℝ) (v : ℂ) (r B a : ℝ) (X : ℝ → ℂ) :=
  ∀ᶠ γ : ℝ in 𝓝[≥] 0, ∃ G : ℝ → ℝ → ℂ, Physical R γ G ∧ G 0 = X ∧
    Window v r B a X (G R)

theorem persist (w : Window v r B a X Y) (p : 0 < a) (h : Approximation R X Y) :
    Local R v r B (a/2) X := by
  filter_upwards [h (a/2) (half_pos p)] with γ m
  obtain ⟨G,d,f,i⟩ := m
  have c := (d.slices R (right_mem_Icc.mpr d.pos.le)).2.1.continuous
  have j := w.change_last c i
  rw [sub_half] at j
  exact ⟨G,d,f,j⟩

theorem from_gap (u : ‖v‖ = 1) (e : Embedded X) (d : Continuous Y)
    (b : B * length X < gap v X Y) (h : Approximation R X Y) :
    ∃ r a, 0 < a ∧ Local R v r B a X := by
  let δ := (gap v X Y-B * length X)/3
  have p : 0 < δ := div_pos (sub_pos.mpr b) (by norm_num)
  have w : Window v (top v X + δ) B δ X Y := by
    refine ⟨u,e,d,lt_add_of_pos_right _ p,?_⟩
    unfold δ gap at *
    linarith
  exact ⟨_,_,half_pos p,persist w p h⟩

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.persist
#print axioms MigrationGeometry.Carrier.Gap.Penalty.from_gap
