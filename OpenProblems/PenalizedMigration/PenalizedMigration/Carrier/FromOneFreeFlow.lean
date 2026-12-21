import PenalizedMigration.Carrier.InteriorCrossing

/-! # One strict free crossing implies simultaneous migration on every bounded penalty interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Gap MaterialGauge
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t T γ : ℝ}
    {q : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
open Repeat
variable {v : ℂ} {B r δ Γ : ℝ}

theorem small_coefficients (p : Evolution freeSpeed T F) (w : Window v r B δ (F 0) (F T))
    (d : 0 < δ) {ε : ℝ} (e : 0 < ε) :
    ∃ a b, Restart F T v r B δ ε a ∧ b ∈ Ioo a T ∧ T - b < ε ∧
      Penalty.Local (b-a) v r B (δ/2) (F a) := by
  obtain ⟨a,h,l⟩ := (early_late p w d e).exists
  have y : ∀ᶠ b in 𝓝[<] T, T-ε < b :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_lt_self T e))
  obtain ⟨b,⟨z,k⟩,m⟩ := (l.and y).exists
  exact ⟨a,b,h,z,by linarith,k⟩

theorem from_window (p : Evolution freeSpeed T F) (w : Window v r B δ (F 0) (F T))
    (d : 0 < δ) (k : 0 ≤ B) (g : 0 ≤ Γ) : Penalty.Crossing Γ B := by
  obtain ⟨_,_,_,_,_,l⟩ := small_coefficients p w d p.pos
  exact l.crossing (half_pos d) k g

/-- No hypothesis about penalized evolution or proximity of solutions is needed. -/
theorem from_free (p : Evolution freeSpeed T F) (u : ‖v‖ = 1) (s : Embedded (F 0))
    (w : B * length (F 0) < gap v (F 0) (F T)) (k : 0 ≤ B) (g : 0 ≤ Γ) :
    Penalty.Crossing Γ B := by
  let ε := (gap v (F 0) (F T) - B * length (F 0)) / 3
  have d : 0 < ε := div_pos (sub_pos.mpr w) (by norm_num)
  apply from_window (v:=v) (r:=top v (F 0) + ε) p _ d k g
  refine ⟨u,s,(trace p.smooth (right_mem_Icc.mpr p.pos.le)).continuous,
    lt_add_of_pos_right _ d,?_⟩
  unfold ε gap at *
  linarith

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.small_coefficients
#print axioms MigrationGeometry.Carrier.Winding.from_window
#print axioms MigrationGeometry.Carrier.Winding.from_free
