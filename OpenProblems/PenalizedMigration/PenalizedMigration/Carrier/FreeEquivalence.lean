import PenalizedMigration.Carrier.FromOneFreeFlow

/-! # Equivalence at each gap ratio, including a common time and a fixed separating line -/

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

def FreeExample (B : ℝ) :=
  ∃ T : ℝ, ∃ F : ℝ → ℝ → ℂ, ∃ v : ℂ, Evolution freeSpeed T F ∧
    ‖v‖ = 1 ∧ Embedded (F 0) ∧ B * length (F 0) < gap v (F 0) (F T)

theorem free_iff (k : 0 ≤ B) (g : 0 ≤ Γ) :
    FreeExample B ↔ Penalty.Crossing Γ B := by
  constructor
  · rintro ⟨_,_,_,p,u,e,h⟩
    exact from_free p u e h k g
  rintro ⟨T,d,X,_,p,s,f,e,j,m⟩
  obtain ⟨F,h,l,v,_⟩ := m 0 (left_mem_Icc.mpr g)
  refine ⟨T,F,-Complex.I,Penalty.free_iff.mp h,by simp,?_,?_⟩
  · rw [l]
    exact (embedded_iff f (s.of_le (by decide))).mpr ⟨e,j⟩
  rw [l]
  exact (lt_add_of_pos_right _ p).trans v

theorem common_iff (k : 0 ≤ B) :
    (∀ Γ : ℝ, 0 ≤ Γ → Penalty.Crossing Γ B) ↔ FreeExample B :=
  ⟨fun h => (free_iff k le_rfl).mpr (h 0 le_rfl),fun h _ g => (free_iff k g).mp h⟩

theorem length_range (p : Evolution freeSpeed T F) (w : Window v r B δ (F 0) (F T))
    (d : 0 < δ) {ε : ℝ} (e : 0 < ε) :
    ∃ a D τ σ, Restart F T v r B δ ε a ∧ 0 < D ∧ 0 < τ ∧ 0 < σ ∧
      ∀ L : ℝ, 0 < L → ∃ U : ℝ → ℂ,
        length U = L ∧ energy U * L = energy (F a) * length (F a) ∧
        Penalty.Common (L^4*τ) (D / L^2) B (L*σ) U := by
  obtain ⟨a,_,x,_,_,y⟩ := small_coefficients p w d e
  obtain ⟨D,τ,σ,m⟩ := y.every_length (half_pos d)
  exact ⟨a,D,τ,σ,x,m⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.free_iff
#print axioms MigrationGeometry.Carrier.Winding.common_iff
#print axioms MigrationGeometry.Carrier.Winding.length_range
