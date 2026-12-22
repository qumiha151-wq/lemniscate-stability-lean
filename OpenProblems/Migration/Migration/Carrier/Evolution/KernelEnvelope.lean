import Migration.Carrier.Evolution.KernelBound

/-! # A common summable sequence controls kernel bounds for all time intervals and both signs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}

structure Clock (A B a b σ : ℝ) : Prop where
  le : a ≤ b
  range : ∀ t ∈ Icc a b, σ*t ∈ Icc A B

structure Majorant (k : ℕ) (M : ℤ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ M n
  sum : Summable (fun n => wt n ^ k * M n)

theorem Majorant.total (p : Majorant k M) : Summable M :=
  p.sum.of_nonneg_of_le p.nn (fun n => le_mul_of_one_le_left (p.nn n) (one_le_pow₀ (wt_one _)))

theorem Rate.envelope (h : Rate c A B d) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ {a b σ : ℝ}, Clock A B a b σ → ∀ (ν : ℝ) (n : ℤ),
      KernelBound d ν a b (M n) (K c σ ν n) ∧ KernelBound d ν a b (M n) (W c σ ν n) := by
  obtain ⟨C,p,u⟩ := h.decay k
  let M (n : ℤ) := C * kernel n / wt n ^ k
  have nn (n) : 0 ≤ M n := div_nonneg (mul_nonneg p.le (kernel_nn n)) (pow_nonneg (wt_pos _).le _)
  have id (n) : wt n^k * M n = C * kernel n := by
    unfold M
    rw [mul_div_cancel₀ _ (pow_ne_zero k (wt_pos _).ne')]
  refine ⟨M,⟨nn,by simpa only [id] using kernel_sum.mul_left C⟩,?_⟩
  intro a b σ g ν n
  have d (t) (ht : t ∈ Icc a b) (s) (hs : s ∈ Icc a b) (v : 0 ≤ ν*(t-s)) :
      ‖K c σ ν n t s‖ + ‖W c σ ν n t s‖ ≤ M n * fade d ν t s := by
    apply le_of_mul_le_mul_left _ (pow_pos (wt_pos n) k)
    rw [← mul_assoc,id]
    exact u (g.range _ hs) (g.range _ ht) v n
  exact ⟨⟨h.K_cont σ ν n,h.pos,nn n,fun t ht s hs v =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (d t ht s hs v)⟩,
    ⟨h.W_cont σ ν n,h.pos,nn n,fun t ht s hs v =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (d t ht s hs v)⟩⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Majorant.total
#print axioms MigrationGeometry.Carrier.Evolution.Rate.envelope
