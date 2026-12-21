import PenalizedMigration.Carrier.FreeEquivalence

/-! # Reduce all bounded penalty intervals to the same free terminal image estimate -/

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

theorem from_slices {U V : ℝ → ℂ} {D : ℕ → ℝ → ℂ} {η R : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℂ} {C : ℝ} (h : Start U D C η) (u : ‖v‖ = 1)
    (w : Continuous V) (g : B*(length U/drift) < gap v U V)
    (z : ∀ᶠ n in atTop, Slab (R n) (F n))
    (d : ∀ᶠ n in atTop, NormalLaw freeSpeed (R n) (F n))
    (m : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (F n)) (Ioc 0 (R n) ×ˢ (univ : Set ℝ)))
    (i : ∀ᶠ n in atTop, F n 0 = Repeat.normalize n (D n))
    (j : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Near (F n (R n)) V δ)
    (k : 0 ≤ B) (gΓ : 0 ≤ Γ) :
    Penalty.Crossing Γ B := by
  obtain ⟨_,_,_,_,p,e,t⟩ := free_from_slices h u w g z d m i j
  exact from_window e t p k gΓ

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.from_slices
