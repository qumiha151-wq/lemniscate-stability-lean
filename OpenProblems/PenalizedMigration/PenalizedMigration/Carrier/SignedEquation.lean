import PenalizedMigration.Carrier.PenalizedFromSlices
import Migration.Carrier.PrescribedTurn

/-! # Signed coverings for a whole interval of physical length penalties -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Signed
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {R T a r B Γ γ δ L : ℝ} {v : ℂ} {n m : ℤ}

theorem physical (p : Physical T γ F) (u : m ≠ 0) : Physical T γ (covers m F) := by
  apply physical_iff.mpr
  apply signed_evolution (physical_iff.mp p) u
  intro Y x
  have d : (m:ℝ) ≠ 0 := by exact_mod_cast u
  rw [Penalty.speed,Penalty.speed,lap_force d,lap_curvature d,Pi.smul_apply,smul_eq_mul,lap]
  ring

structure Target (n : ℤ) (T Γ B a : ℝ) (X : ℝ → ℂ) : Prop where
  duration : 0 < T
  margin : 0 < a
  start : Turns X n
  simple : Embedded X ↔ |n| = 1
  flows : ∀ γ ∈ Icc 0 Γ, ∃ G : ℝ → ℝ → ℂ,
    Physical T γ G ∧ G 0 = X ∧ (∀ t ∈ Icc 0 T, Turns (G t) n) ∧
    B * length X + a < gap (-Complex.I) X (G T) ∧
    ∀ x, 0 < (X x).im ∧ (G T x).im < -(B*length X+a) ∧ (G T x).im < 0

end Signed

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Signed.physical
