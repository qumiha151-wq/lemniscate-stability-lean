import Migration.Carrier.LongPeriod.LineEquation

/-! # Measure the reconstructed solution, derivative and error in the original physical frequency norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable [CompleteSpace E] {f z : ℤ → ℤ → E} {y : ℤ → ℤ → Paths a b}
variable {C D H L : ℝ}

structure Approx (h : Rate c A B d) (g : Clock A B a b σ) {S : Scale a b E}
    (T : Times S) (N : ℤ) (j : ℕ) (F : ℤ → E) (Y : ℤ → Paths a b) (Z : ℤ → E)
    (B D : ℝ) : Prop where
  time : ∀ q, Evolves (Y q) (S.into (Z q))
  continuous : OrderSum (weight N) j Y
  temporal : OrderSum (weight N) j Z
  spatial : OrderSum (weight N) (j+4) (S.out ∘ Y)
  bound : orderNorm (weight N) j Z + orderNorm (weight N) (j+4) (S.out ∘ Y) ≤ B
  residual : OrderSum (weight N) j (lhs h g T N Y Z - F)
  small : orderNorm (weight N) j (lhs h g T N Y Z - F) ≤ D

omit [CompleteSpace E] in
theorem line_bounds (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (w : Mixed wt (j+4) wt j y) (t : Mixed wt (j+4) wt j z)
    (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y))
    (l : mixedNorm wt (j+4) wt j z + mixedNorm wt (j+4) wt (j+4) (Frozen.pathValue S y) ≤ L) :
    OrderSum (weight N) j (fold N r y) ∧ OrderSum (weight N) j (fold N r z) ∧
    OrderSum (weight N) (j+4) (S.out ∘ fold N r y) ∧
    orderNorm (weight N) j (fold N r z) +
      orderNorm (weight N) (j+4) (S.out ∘ fold N r y) ≤ 2^(j+4) * L := by
  rw [line_value N r S w]
  obtain ⟨a,b⟩ := line_estimate p u t (Nat.le_add_right j 4) le_rfl
  obtain ⟨e,o⟩ := fold_bound p u v
  have m := (mixed_nn (fun i => (wt_pos i).le) (fun i => (wt_pos i).le) (j+4) j z)
  have b' := b.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right j 4)) m)
  refine ⟨(line_estimate p u w (Nat.le_add_right j 4) le_rfl).1,a,e,(add_le_add b' o).trans ?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left l (by positivity)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_bounds
