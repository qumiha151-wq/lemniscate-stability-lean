import Migration.Carrier.MovingFrame.MatrixDerivatives

/-! # A single differential term on polynomially weighted spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  {V : Times S} {M : Mat} {q : ℕ} {L : DataSum E →L[ℂ] DataSum E}

def block (a b : ℝ) (r : ℕ) (M : Mat) (i j : Slot) : Paths a b :=
  diffSymbol j.2 ^ r • (M i.1 j.1).coef a b (i.2-j.2)

def Term (p q r : ℕ) (M : Mat) (V : Times S) (L : DataSum E →L[ℂ] DataSum E) :=
  Weighted p q L (fun i j => V.op (block a b r M i j))

theorem term_exists [CompleteSpace E] (V : Times S) (M : Mat) (h : p+r ≤ q) :
    ∃ L, Term p q r M V L := by
  apply EntryBound.weighted
  apply Macro.entry_bound
  intro k
  obtain ⟨U,w,e⟩ := four_entries M a b k
  refine ⟨U,w,fun i j x => ?_⟩
  let m := i.2-j.2
  have hs : 1 ≤ size j := wt_one _
  have v : ‖block a b r M i j‖ ≤ size j^r * U m := by
    rw [block,norm_smul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (diff_bound _) _) (e _ _ _)
      (norm_nonneg _) (pow_nonneg (size_pos j).le _)
  calc
    _ ≤ size j^p * (size j^r * U m * ‖x‖) := mul_le_mul_of_nonneg_left
      ((V.bound _ x).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _)))
        (pow_nonneg (size_pos j).le _)
    _ = U m * size j^(p+r) * ‖x‖ := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs h) (w.nn m)) (norm_nonneg _)

theorem Term.row (u : Term p q r M V L) (f : DataSum E) (i : Slot) :
    HasSum (fun j => V.op (block a b r M i j) (raw q j f)) (raw p i (L f)) :=
  Weighted.row u f i

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.term_exists
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.row
