import Migration.Carrier.Frequency.WeightedTransfer
import Mathlib.Analysis.Complex.Basic

/-! # Two-way weighted absolute sums, without min-max estimates or eigenvalue counting -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ι : Type*} {K : ℤ → ℝ} {ξ : ℝ} {μ : ι → ℝ} {u : ι → ℤ → ℝ}

theorem two_way (a : Family K ξ μ u) (d : Rapid K) (h : |ξ| ≤ 1) (k : ℕ) :
    Transfer (fun i => eig (μ i)^k) (fun n => wt n ^ k) u (factor K k*budget) ∧
    Transfer (fun n => wt n ^ k) (fun i => eig (μ i)^k) (fun n i => u i n)
      (2*factor K k*budget) := by
  constructor
  · exact ⟨fun i => (a.env i).nn,fun n => one_le_pow₀ (wt_one n),
      fun i => ((a.env i).column d h k).1,fun i => ((a.env i).column d h k).2⟩
  refine ⟨fun n i => (a.env i).nn n,fun i => one_le_pow₀ (eig_one _),
    fun n => (a.row d h k n).1,?_⟩
  intro n
  exact (a.row d h k n).2.trans_eq (by ring)

theorem Transfer.banach {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {w : I → ℝ} {v : J → ℝ} {b : I → J → ℝ} {C : ℝ}
    (t : Transfer w v b C) {A : I → J → ℂ} (m : ∀ i j, ‖A i j‖ ≤ b i j)
    {x : I → E} (s : Summable (fun i => w i*‖x i‖)) :
    (∀ j, Summable (fun i => A i j • x i)) ∧
    Summable (fun j => v j*‖∑' i, A i j • x i‖) ∧
    (∑' j, v j*‖∑' i, A i j • x i‖) ≤ C*∑' i, w i*‖x i‖ := by
  apply t.apply (f := fun i => ‖x i‖) (fun _ => norm_nonneg _) s
  intro i j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (m i j) (norm_nonneg _)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.two_way
#print axioms MigrationGeometry.Carrier.Frequency.Transfer.banach
