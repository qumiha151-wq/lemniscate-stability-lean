import Migration.Carrier.Evolution.FrozenJoint

/-! # Equation (10.8) with constants uniform in the time interval and the allowed Bloch phases -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a b : ℝ} {S : Scale a b E}
variable [CompleteSpace E]
variable {A B d σ δ : ℝ} {c : ℝ × ℝ → ℝ} {M : ℤ → ℝ}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {ρ : ℝ} {f : ℤ → ℤ → E}

theorem frozen_inverse (r : 0 < ρ) (k j : ℕ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧
      ∀ ξ : ℝ, |ξ| ≤ 1 → Allowed ρ ξ → ∃ D : JacobiBasis ξ,
        ∀ {a b σ}, ∀ g : Clock A B a b σ, Joint D h g k j C H := by
  obtain ⟨K⟩ := constants h r k
  obtain ⟨w,u,v⟩ := K.nonneg j
  refine ⟨_,_,add_nonneg u v,w,fun ξ p α => ?_⟩
  obtain ⟨D⟩ := jacobi_basis p
  exact ⟨D,fun g => K.joint D g r p α j⟩

theorem inverse_for_basis (r : 0 < ρ) (k j : ℕ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧
      ∀ {ξ : ℝ}, |ξ| ≤ 1 → Allowed ρ ξ → ∀ D : JacobiBasis ξ,
        ∀ {a b σ}, ∀ g : Clock A B a b σ, Joint D h g k j C H := by
  obtain ⟨K⟩ := constants h r k
  obtain ⟨w,u,v⟩ := K.nonneg j
  exact ⟨_,_,add_nonneg u v,w,fun {_} p α D {_ _ _} g => K.joint D g r p α j⟩

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.frozen_inverse
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.inverse_for_basis
