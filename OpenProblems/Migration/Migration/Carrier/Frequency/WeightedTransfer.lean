import Migration.Carrier.Frequency.BesselRows

/-! # Apply absolute column bounds to Banach-valued data without any scalar time interchange -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {I J : Type*} {u : I → J → ℝ} {w : I → ℝ} {v : J → ℝ} {C : ℝ}

structure Transfer (w : I → ℝ) (v : J → ℝ) (u : I → J → ℝ) (C : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ u i j
  one : ∀ j, 1 ≤ v j
  col : ∀ i, Summable (fun j => v j*u i j)
  bound : ∀ i, (∑' j, v j*u i j) ≤ C*w i

variable (a : Transfer w v u C) {f : I → ℝ} (p : ∀ i, 0 ≤ f i)
    (s : Summable (fun i => w i*f i))
include a p s

theorem Transfer.absolute :
    Summable (fun b : I × J => v b.2*u b.1 b.2*f b.1) ∧
    (∑' i, ∑' j, v j*u i j*f i) ≤ C*∑' i, w i*f i := by
  have n (i : I) (j : J) := mul_nonneg
    (mul_nonneg (zero_le_one.trans (a.one j)) (a.nn i j)) (p i)
  have k (i : I) : (∑' j, v j*u i j*f i) ≤ C*(w i*f i) := by
    rw [tsum_mul_right,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.bound i) (p i)
  have m : Summable (fun i => ∑' j, v j*u i j*f i) := by
    apply (s.mul_left C).of_nonneg_of_le _ k
    exact fun i => tsum_nonneg (n i)
  constructor
  · rw [summable_prod_of_nonneg (fun b => n b.1 b.2)]
    exact ⟨fun i => (a.col i).mul_right (f i),m⟩
  · rw [← tsum_mul_left (f := fun i => w i*f i) (a := C)]
    exact m.tsum_le_tsum k (s.mul_left C)

theorem Transfer.apply {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : I → J → E) (b : ∀ i j, ‖g i j‖ ≤ u i j*f i) :
    (∀ j, Summable (fun i => g i j)) ∧
      Summable (fun j => v j*‖∑' i, g i j‖) ∧
      (∑' j, v j*‖∑' i, g i j‖) ≤ C*∑' i, w i*f i := by
  obtain ⟨d,l⟩ := a.absolute p s
  have h (j : J) : 0 ≤ v j := zero_le_one.trans (a.one j)
  have y (i : I) (j : J) : v j*‖g i j‖ ≤ v j*u i j*f i := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b i j) (h j)
  have t (j : J) : Summable (fun i => ‖g i j‖) :=
    (d.prod_symm.prod_factor j).of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => (le_mul_of_one_le_left (norm_nonneg _) (a.one j)).trans (y i j))
  have r (j : J) : v j*‖∑' i, g i j‖ ≤ ∑' i, v j*u i j*f i := by
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (t j)) (h j)).trans
    rw [← tsum_mul_left]
    exact ((t j).mul_left _).tsum_le_tsum (fun i => y i j) (d.prod_symm.prod_factor j)
  have m : Summable (fun j => v j*‖∑' i, g i j‖) :=
    d.prod_symm.prod.of_nonneg_of_le (fun j => mul_nonneg (h j) (norm_nonneg _)) r
  refine ⟨fun j => (t j).of_norm,m,(m.tsum_le_tsum r d.prod_symm.prod).trans ?_⟩
  exact (Summable.tsum_comm (f := fun i j => v j*u i j*f i) d).le.trans l

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Transfer.absolute
#print axioms MigrationGeometry.Carrier.Frequency.Transfer.apply
