import Migration.LabelTable
import Migration.LabelBlocks

/-! Exact reverse prefix sums on a mesh. All root values in the embedded
table are multiples of 1/4096, so integer accumulation incurs no rounding. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate
open LabelTable
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def sample (i : ℕ) : Row := (rows[i]?).getD ⟨0,1,0,1,0,1⟩
def root (i : ℕ) : ℝ := (sample i).root

theorem sample_eq (i : Fin 454) : sample i.val = row i := by
  have he : rows[i.val]? = some (row i) := List.getElem?_eq_some_iff.mpr
    ⟨by rw [count]; exact i.isLt, rfl⟩
  rw [sample,he]
  rfl

theorem root_eq (i : Fin 454) : root i.val = (row i).root := by rw [root,sample_eq]

def ticks (q : Row) : ℕ := q.rootNum * 4096 / q.rootDen
def aligned (q : Row) : Bool :=
  decide (0 < q.rootDen ∧ ticks q * q.rootDen = q.rootNum * 4096)

theorem aligned_table : rows.all aligned = true := by decide +kernel

theorem root_ticks (i : ℕ) : root i = ticks (sample i) / (4096:ℝ) := by
  have good : aligned (sample i) = true := by
    by_cases hi : i < 454
    · have a : sample i = row ⟨i,hi⟩ := sample_eq ⟨i,hi⟩
      rw [a]
      exact List.all_eq_true.mp aligned_table _ (List.get_mem _ _)
    · have he : rows[i]? = none := List.getElem?_eq_none (by rw [count]; omega)
      rw [sample,he]
      decide
  unfold aligned at good
  obtain ⟨pos,eq⟩ := of_decide_eq_true good
  unfold root Row.root
  apply (div_eq_div_iff (by exact_mod_cast pos.ne') (by norm_num : (4096:ℝ) ≠ 0)).mpr
  exact_mod_cast eq.symm

/-- The integer numerator without the common clock or root denominators. -/
def tally (delta : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally delta n + delta (453-n) * ticks (sample (453-n)) ^ 4

theorem tally_mono (delta : ℕ → ℕ) : Monotone (tally delta) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tally]
  exact Nat.le_add_right _ _

def denominator (scale : ℕ) : ℕ := 2 * scale * 4096^4
def duration (delta : ℕ → ℕ) (scale i : ℕ) : ℝ := delta i / (2 * (scale:ℝ))

theorem rate_sum (delta : ℕ → ℕ) (scale n : ℕ) :
    (∑ i ∈ Finset.range n, (1005/1000) * duration delta scale (453-i) * root (453-i)^4) =
      (1005/1000) * ((tally delta n:ℝ) / denominator scale) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,tally,root_ticks (453-n)]
    unfold duration denominator
    push_cast
    rw [add_div,mul_add,div_pow]
    ring

/-- Monotonicity reduces the 454 prefix comparisons to four integer tests. -/
theorem rate_bound {delta : ℕ → ℕ} {scale : ℕ} (ps : 0 < scale)
    (b₁ : 1005 * tally delta 320 ≤ 693 * 24 * denominator scale)
    (b₂ : 1005 * tally delta 336 ≤ 693 * 29 * denominator scale)
    (b₃ : 1005 * tally delta 352 ≤ 693 * 31 * denominator scale)
    (b₄ : 1005 * tally delta 454 ≤ 693 * 32 * denominator scale)
    {j : ℕ} (hj : j < 454) :
    2 * (∑ i ∈ Finset.range (j+1), (1005/1000) * duration delta scale (453-i) *
      root (453-i)^4) ≤ Panel.ceilingRate j := by
  have h : 1005 * tally delta (j+1) ≤ 693 * Panel.levels j * denominator scale := by
    unfold Panel.levels
    split
    · exact (Nat.mul_le_mul_left 1005 (tally_mono delta (show j+1 ≤ 320 by omega))).trans b₁
    split
    · exact (Nat.mul_le_mul_left 1005 (tally_mono delta (show j+1 ≤ 336 by omega))).trans b₂
    split
    · exact (Nat.mul_le_mul_left 1005 (tally_mono delta (show j+1 ≤ 352 by omega))).trans b₃
    · exact (Nat.mul_le_mul_left 1005 (tally_mono delta (show j+1 ≤ 454 by omega))).trans b₄
  have h' : 1005 * (tally delta (j+1):ℝ) ≤ 693 * Panel.levels j * denominator scale := by
    exact_mod_cast h
  have pos : 0 < (denominator scale:ℝ) := by unfold denominator; positivity
  rw [rate_sum,Panel.ceilingRate]
  field_simp
  linarith only [h']

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.aligned_table
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.root_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.root_ticks
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.rate_sum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.rate_bound
