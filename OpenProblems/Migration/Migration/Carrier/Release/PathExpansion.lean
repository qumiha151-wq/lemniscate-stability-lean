import Migration.Carrier.Release.CompactCells

/-! # Winding estimates uniform over arbitrary continuous paths through a compact family -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)

variable (γ : C(Icc a b,K))

include h

theorem path_cont (m l : ℤ) :
    Continuous (fun t : Icc a b => double F (γ t) m l) := by
  let g (z : (Icc a b × ℝ) × ℝ) := F (γ z.1.1,z.1.2,z.2)
  have v : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h.regular _ (γ z.1.1).property z.1.2 z.2).continuousAt.comp
      (f:=fun w : (Icc a b × ℝ) × ℝ => ((γ w.1.1:P),w.1.2,w.2))
      (((γ.continuous.comp continuous_fst.fst).subtype_val.prodMk
        (continuous_fst.snd.prodMk continuous_snd)).continuousAt)
  exact cf_continuous (cf_continuous v l) m

def paths (m l : ℤ) : Paths a b :=
  ⟨fun t => double F (γ t) m l,h.path_cont γ m l⟩

include c

theorem path_decay (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (γ : C(Icc a b,K)) (m l : ℤ),
      wt m ^ j * (wt l ^ k * ‖h.paths γ m l‖) ≤ C := by
  obtain ⟨C,r,w⟩ := h.coeff_decay c j k
  refine ⟨C,r,?_⟩
  intro a b γ m l
  have p := pow_pos (wt_pos m) j
  have q := pow_pos (wt_pos l) k
  rw [mul_comm,← le_div_iff₀ p,mul_comm,← le_div_iff₀ q]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [le_div_iff₀ q,mul_comm,le_div_iff₀ p,mul_comm]
  exact w _ (γ t).property m l

end Family

end

/-! ## Summing the coincident frequencies on the winding line -/

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)

variable (γ : C(Icc a b,K))
include h c

theorem path_moment (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (γ : C(Icc a b,K)), Mixed wt j wt k (h.paths γ) ∧
      mixedNorm wt j wt k (h.paths γ) ≤ C := by
  obtain ⟨C,r,b⟩ := h.path_decay c (j+2) (k+2)
  have a := square_sum.mul_left C
  refine ⟨∑' i, C * squareKernel i,tsum_nonneg (fun i => mul_nonneg r
    (mul_nonneg (kernel_nn i.1) (kernel_nn i.2))),?_⟩
  intro a₀ b₀ γ
  have w (p : ℤ × ℤ) := moment_kernel (b γ p.1 p.2)
  have s : Mixed wt j wt k (h.paths γ) := (mixed_iff wt_pos wt_pos).mpr
    (a.of_nonneg_of_le (fun p => mul_nonneg (pow_pos (wt_pos _) _).le
      (mul_nonneg (pow_pos (wt_pos _) _).le (norm_nonneg _))) w)
  exact ⟨s,hasSum_le w (weighted_sum s) a.hasSum⟩


theorem double_sum (τ : Icc a b) (x y : ℝ) (s : Mixed wt j wt k (h.paths γ)) :
    HasSum (CellFourier.term (h.paths γ) τ y x) (F (γ τ,y,x)) := by
  have r := term_sum τ x s y
  have z (l) := (h.slow_value c (γ τ).property l y).mul_right
    (Frequency.mode 0 l x)
  have w := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr r.hasSum
  have v := w.prod_fiberwise (g:=fun l => innerCF F (γ τ) l y * Frequency.mode 0 l x) z
  exact (v.unique (h.fast_value (γ τ).property y x)) ▸ r.hasSum

theorem uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (γ : C(Icc a b,K)) {N : ℤ}, 0 < N →
      ∀ f : ℝ → ℝ → ℂ, (∀ t : Icc a b, ∀ x, f t x = F (γ t,(N:ℝ)⁻¹*x,x)) →
        ∃ z : ℤ → Paths a b, Expansion N j z f C := by
  obtain ⟨C,r,t⟩ := h.path_moment c j j
  refine ⟨2^j*C,by positivity,?_⟩
  intro a b γ N n f e
  obtain ⟨q,l⟩ := t γ
  obtain ⟨s,d⟩ := fold_bound n (r:=0) (by simp [waveNo]) q
  refine ⟨_,s,d.trans (mul_le_mul_of_nonneg_left l (by positivity)),?_⟩
  intro τ x
  rw [e τ x]
  exact recover_fold τ x n q (h.double_sum c γ τ x _ q)

end Family

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.Family.path_decay
#print axioms MigrationGeometry.Carrier.Release.Family.path_moment
#print axioms MigrationGeometry.Carrier.Release.Family.uniform
