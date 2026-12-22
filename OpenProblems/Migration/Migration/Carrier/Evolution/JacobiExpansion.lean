import Migration.Carrier.Evolution.JacobiDouble

/-! # The exact fourth-order Fourier multiplier and its divergence-form correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (D : JacobiBasis ξ) {x : D.I → E}

def jacobi (ξ : ℝ) (y : ℤ → E) (l : ℤ) :=
  diagonal ξ l • y l + ∑' m, term ξ l m • y (l-m)

theorem jacobi_series (p : |ξ| ≤ 1) (s : OrderSum (eig ∘ D.μ) (j+4) x) (l : ℤ) :
    HasSum (fun m => term ξ l m • synth ξ D.F x (l-m))
      (synth ξ D.F (fun i => (D.μ i:ℂ) • x i) l - diagonal ξ l • synth ξ D.F x l) := by
  have z := D.system.synthesis p s
  have u := D.system.synthesis p (spectral_action s).1
  apply swap_series (row_absolute D s l) (fun i => (jacobi_row D i l).smul_const (x i))
  · intro m
    apply (((z.1 (l-m)).hasSum).const_smul _).congr_fun
    exact fun i => mul_smul ..
  apply (((u.1 l).hasSum).sub (((z.1 l).hasSum).const_smul _)).congr_fun
  intro i
  rw [sub_mul,sub_smul,mul_smul,mul_smul,smul_comm (D.μ i:ℂ)]

theorem jacobi_synth (p : |ξ| ≤ 1) (s : OrderSum (eig ∘ D.μ) (j+4) x) :
    jacobi ξ (synth ξ D.F x) = synth ξ D.F (fun i => (D.μ i:ℂ) • x i) := by
  funext l
  rw [jacobi,(jacobi_series D p s l).tsum_eq,add_sub_cancel]

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_series
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_synth
