import Migration.Carrier.Evolution.RestoreProduct

/-! # An integrated Fourier equation for the restored solution -/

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

def Solves (f : ℤ → ℤ → E) (y : ℤ → ℤ → Paths a b) (z w : ℤ → ℤ → E) :=
  ∀ n l, Evolves (y n l) (S.into (z n l)) ∧
    HasSum (fun m => T.op (h.multiplier g m) (w (n-m) l)) (f n l - z n l)

theorem restore_equation (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x)
    (r : Rate.Family h g D.μ k M) (u : 0 < δ)
    (v : ∀ i, δ ≤ |D.μ i| ∨ Function.swap x i = 0) :
    Solves h g T (restore D x) (restore D (h.traj g S D.μ x))
      (restore D (h.speed g S D.μ x))
      (restore D (action D.μ (h.amplitude g S D.μ x))) := by
  have q (i) : 0 < (eig ∘ D.μ) i := eig_pos _
  have a := r.cont S q s
  have b := (r.speed S q s).1
  have e := (r.operator S u v s).1
  intro n l
  exact ⟨restore_evolves D p a b (fun i m => (h.evolution g S s i m).1) n l,
    restore_convolution D h g T p s b e n l⟩

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_equation
