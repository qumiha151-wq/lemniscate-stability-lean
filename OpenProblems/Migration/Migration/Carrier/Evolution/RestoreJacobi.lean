import Migration.Carrier.Evolution.JacobiOperator

/-! # Identify the restored spectral force with the Jacobi differential operator -/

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

def pathValue (S : Scale a b E) (y : ℤ → ℤ → Paths a b) (n : ℤ) := S.out ∘ y n

theorem restore_value (p : |ξ| ≤ 1) {y : ℤ → D.I → Paths a b}
    (s : Mixed wt k (eig ∘ D.μ) j y) (S : Scale a b E) :
    pathValue S (restore D y) = restore D (fun n => S.out ∘ y n) :=
  funext fun n => funext fun l => restore_map D p s S.out n l

theorem restore_jacobi (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x)
    (r : Rate.Family h g D.μ k M) (u : 0 < δ)
    (v : ∀ i, δ ≤ |D.μ i| ∨ Function.swap x i = 0) :
    jacobi ξ ∘ pathValue S (restore D (h.traj g S D.μ x)) =
      restore D (action D.μ (h.amplitude g S D.μ x)) := by
  rw [restore_value D p (r.cont S (fun i => eig_pos (D.μ i)) s)]
  exact funext fun n => jacobi_synth D p ((r.gain S u v s).1.row n)

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_value
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_jacobi
