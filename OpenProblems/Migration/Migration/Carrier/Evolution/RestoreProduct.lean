import Migration.Carrier.Evolution.RestorePaths

/-! # The Fourier equation has the original coefficient multiplying the spectral action -/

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

theorem restore_convolution (p : |ξ| ≤ 1) (s : Mixed wt k (eig ∘ D.μ) j x)
    (t : Mixed wt k (eig ∘ D.μ) j (h.speed g S D.μ x))
    (w : Mixed wt k (eig ∘ D.μ) j (action D.μ (h.amplitude g S D.μ x))) (n l : ℤ) :
    HasSum (fun m => T.op (h.multiplier g m)
      (restore D (action D.μ (h.amplitude g S D.μ x)) (n-m) l))
      (restore D x n l - restore D (h.speed g S D.μ x) n l) := by
  let C := ∑' m, ‖h.multiplier g m‖
  have u (m z) : ‖T.op (h.multiplier g m) z‖ ≤ C * ‖z‖ :=
    (T.bound _ _).trans (mul_le_mul_of_nonneg_right
      ((h.multiplier_sum g).le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _))
  apply across_series (fun i => coefficient_le D i l) u
    (w.absolute wt_one (fun i => eig_one (D.μ i))) (h.convolution g T s n)
    (fun m => restore_sum D p w m l)
  apply ((restore_sum D p s n l).sub (restore_sum D p t n l)).congr_fun
  intro i
  rw [smul_sub]

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.restore_convolution
