import Migration.Carrier.Evolution.ScaledKernel

/-! # Simultaneous exponential and weighted Fourier decay of the propagator and rate times propagator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}

def K (c : ℝ × ℝ → ℝ) (σ ν : ℝ) (n : ℤ) (t s : ℝ) := cf 0 (propagator c σ ν t s) n
def W (c : ℝ × ℝ → ℝ) (σ ν : ℝ) (n : ℤ) (t s : ℝ) := cf 0 (weighted c σ ν t s) n

theorem norm_scaled (x : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    ‖cf 0 (fun y => (Real.exp x:ℂ)*f y) n‖ = Real.exp x * ‖cf 0 f n‖ := by
  rw [cf_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Rate.decay (h : Rate c A B d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ ν t s : ℝ}, σ*s ∈ Icc A B → σ*t ∈ Icc A B →
      0 ≤ ν*(t-s) → ∀ n,
      wt n ^ k * (‖K c σ ν n t s‖ + ‖W c σ ν n t s‖) ≤
        C * kernel n * Real.exp (-d*(ν*(t-s))) := by
  obtain ⟨P,p,w⟩ := h.family.majorant (compact_windows A B) k
  obtain ⟨Q,q,v⟩ := h.weighted_family.majorant (compact_windows A B) k
  refine ⟨P+Q,add_pos p q,?_⟩
  intro σ ν t s a b j n
  have e := window_mem a b j
  have y := add_le_add (w _ e n) (v _ e n)
  obtain ⟨l,m⟩ := h.split_kernel a b j
  rw [K,W,l,m,norm_scaled,norm_scaled,← mul_add,mul_left_comm,mul_add (wt n ^ k),
    mul_comm _ (Real.exp _),add_mul P Q]
  exact mul_le_mul_of_nonneg_left y (Real.exp_pos _).le

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.decay
