import Migration.Carrier.Evolution.FrozenGap

/-! # A Fourier solution for separated Bloch phases and the periodic complement -/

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

def solution (S : Scale a b E) (f : ℤ → ℤ → E) :=
  restore D (h.traj g S D.μ (resolve D f))

def derivative (S : Scale a b E) (f : ℤ → ℤ → E) :=
  restore D (h.speed g S D.μ (resolve D f))

theorem solves (p : |ξ| ≤ 1) (q : 0 < ρ) (α : Allowed ρ ξ) (s : Mixed wt k wt j f) :
    Equation h g T ξ (project D f) (solution D h g S f) (derivative D h g S f) := by
  obtain ⟨_,_,r⟩ := h.all_bounds k
  have e := (resolve_bound D p s).1
  obtain ⟨δ,u,b⟩ := gap_exists q
  exact jacobi_evolution D h g T p e ⟨(r g 0).major,fun _ => r g _⟩ u (active D b α f)

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.solves
