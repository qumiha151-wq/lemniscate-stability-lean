import Migration.Carrier.CellFourier.CellDecay

/-! # Uniform mixed moments in the time supremum norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

include h v g in
theorem paths_continuous (m l : ℤ) :
    Continuous (fun t : Icc a₀ b₀ => coeff F e (σ*t) m l) := by
  let G (p : (Icc a₀ b₀ × ℝ) × ℝ) := F (e,p.2,σ*p.1.1,p.1.2)
  have c : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (h.smooth (e,p.2,σ*p.1.1,p.1.2) ⟨v,g.range _ p.1.1.property⟩).continuousAt.comp
      (f:=fun q : (Icc a₀ b₀ × ℝ) × ℝ => (e,q.2,σ*q.1.1,q.1.2)) (by fun_prop)
  exact cf_continuous (cf_continuous c l) m

def paths (m l : ℤ) : Paths a₀ b₀ :=
  ⟨fun t => coeff F e (σ*t) m l,paths_continuous h v g m l⟩

include h in
theorem path_decay (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {e} (v : e ∈ Icc (-δ) δ), e ≠ 0 →
      ∀ {a₀ b₀ σ} (g : Clock A B a₀ b₀ σ) (m l : ℤ),
      wt m ^ j * (wt l ^ k * ‖paths h v g m l‖) ≤ C := by
  obtain ⟨C,r,w⟩ := coeff_decay h isCompact_Icc j k
  refine ⟨C,r,?_⟩
  intro e v u a₀ b₀ σ g m l
  have p := pow_pos (wt_pos m) j
  have q := pow_pos (wt_pos l) k
  rw [mul_comm,← le_div_iff₀ p,mul_comm,← le_div_iff₀ q]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [le_div_iff₀ q,mul_comm,le_div_iff₀ p,mul_comm]
  exact w e v u (σ*t) (g.range _ t.property) m l

end

/-! ## Uniform mixed moments for every compatible time dilation -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

open LongPeriod
variable {A B a₀ b₀ σ : ℝ} {N : ℤ} (h : Coefficient (Icc A B) δ F)
  (v : e ∈ Icc (-δ) δ) (u : e ≠ 0) (g : Clock A B a₀ b₀ σ)

def squareKernel (p : ℤ × ℤ) := kernel p.1 * kernel p.2

theorem square_sum : Summable squareKernel :=
  kernel_sum.mul_of_nonneg kernel_sum kernel_nn kernel_nn

theorem moment_kernel {C r : ℝ}
    (q : wt m ^ (j+2) * (wt l ^ (k+2) * r) ≤ C) :
    wt m ^ j * (wt l ^ k * r) ≤ C * squareKernel (m,l) := by
  change _ ≤ C * (1 / wt m ^ 2 * (1 / wt l ^ 2))
  rw [one_div_mul_one_div,← div_eq_mul_one_div]
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos (wt_pos m)) (sq_pos_of_pos (wt_pos l)))]
  rw [pow_add,pow_add] at q
  exact le_trans (le_of_eq (by ring)) q

include h in
theorem path_moment (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e} (v : e ∈ Icc (-δ) δ), e ≠ 0 →
      ∀ {a₀ b₀ σ} (g : Clock A B a₀ b₀ σ), Mixed wt j wt k (paths h v g) ∧
      mixedNorm wt j wt k (paths h v g) ≤ C := by
  obtain ⟨C,r,b⟩ := path_decay h (j+2) (k+2)
  have a := square_sum.mul_left C
  refine ⟨∑' i, C * squareKernel i,tsum_nonneg (fun i => mul_nonneg r.le
    (mul_nonneg (kernel_nn i.1) (kernel_nn i.2))),?_⟩
  intro e v u a₀ b₀ σ g
  have w (p : ℤ × ℤ) := moment_kernel (b v u g p.1 p.2)
  have s : Mixed wt j wt k (paths h v g) := (mixed_iff wt_pos wt_pos).mpr
    (a.of_nonneg_of_le (fun p => mul_nonneg (pow_pos (wt_pos _) _).le
      (mul_nonneg (pow_pos (wt_pos _) _).le (norm_nonneg _))) w)
  exact ⟨s,hasSum_le w (weighted_sum s) a.hasSum⟩

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.paths_continuous
#print axioms MigrationGeometry.Carrier.CellFourier.path_decay
#print axioms MigrationGeometry.Carrier.CellFourier.path_moment
