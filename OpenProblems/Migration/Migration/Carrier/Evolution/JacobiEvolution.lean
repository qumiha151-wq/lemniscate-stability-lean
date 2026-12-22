import Migration.Carrier.Evolution.RestoreJacobi

/-! # An equation entirely in slow and fast Fourier coordinates -/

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
  {x : ℤ → D.I → E}

def Equation (ξ : ℝ) (f : ℤ → ℤ → E) (y : ℤ → ℤ → Paths a b) (z : ℤ → ℤ → E) :=
  Solves h g T f y z (jacobi ξ ∘ pathValue S y) ∧
  ∀ n l, Summable (fun m => term ξ l m • pathValue S y n (l-m))

theorem jacobi_evolution (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x)
    (r : Rate.Family h g D.μ k M) (u : 0 < δ)
    (v : ∀ i, δ ≤ |D.μ i| ∨ Function.swap x i = 0) :
    Equation h g T ξ (restore D x) (restore D (h.traj g S D.μ x))
      (restore D (h.speed g S D.μ x)) := by
  constructor
  · rw [restore_jacobi D h g p s r u v]
    exact restore_equation D h g T p s r u v
  rw [restore_value D p (r.cont S (fun i => eig_pos (D.μ i)) s)]
  exact fun n l => (jacobi_series D p ((r.gain S u v s).1.row n) l).summable

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_evolution
