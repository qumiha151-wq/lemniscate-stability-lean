import LengthGrowth.ActualFlow.ShortSigned

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short.Signed
open Tail Matching RealPlanes

def grid : ℤ := 2^128
def omegaInt : ℤ := 39144488583636033607224698318675318085

theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid]

def scale (p : Polynomial ℤ) (t : ℝ) := value p t / (grid:ℝ)
def cap (n : ℕ) (p : Polynomial ℤ) (b : ℤ) := (magp n p b : ℝ) / (grid:ℝ)

theorem cap_nonneg (n : ℕ) (p : Polynomial ℤ) (b : ℤ) : 0 ≤ cap n p b := by
  have h : 0 ≤ magp n p b := (abs_nonneg _).trans (le_max_left _ _)
  exact div_nonneg (by exact_mod_cast h) grid_pos.le

def earlyMu (n : ℕ) (k f g : Polynomial ℤ) : ℝ :=
  earlyRate ((floorp n k:ℝ)/(grid:ℝ)) (cap n k 0) (cap n f 0) (cap n g 0)

def lateMu (n : ℕ) (k f g : Polynomial ℤ) : ℝ :=
  lateRate (cap n k 0) (cap n k grid) (cap n f (grid/2)) (cap n g (-omegaInt))

theorem earlyMu_pos (n : ℕ) (k f g : Polynomial ℤ) : 0 ≤ earlyMu n k f g := by
  unfold earlyMu earlyRate
  apply div_nonneg _ (by norm_num)
  exact (add_nonneg zero_le_one (cap_nonneg n g 0)).trans (le_max_right _ _)

theorem lateMu_pos (n : ℕ) (k f g : Polynomial ℤ) : 0 ≤ lateMu n k f g := by
  apply add_nonneg (by norm_num : (0:ℝ) ≤ 29/100)
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
  exact (add_nonneg (cap_nonneg n k grid) (cap_nonneg n f (grid/2))).trans (le_max_right _ _)

/-- The same trial segment can supply comparisons on all its
subintervals. A local polynomial argument is supplied at each time. -/
structure Segment (Y : ℝ → State) (a b : ℝ) (n : ℕ) (k f g : Polynomial ℤ) : Prop where
  dk : k.natDegree ≤ n
  df : f.natDegree ≤ n
  dg : g.natDegree ≤ n
  eval : ∀ s ∈ Ioo a b, ∃ t ∈ Icc (0:ℝ) 1,
    Y s 0 = scale k t ∧ Y s 2 = scale f t ∧ Y s 3 = scale g t

namespace Segment
variable {Y : ℝ → State} {a b : ℝ} {n : ℕ} {k f g : Polynomial ℤ}
  (d : Segment Y a b n k f g)
include d

theorem early_on {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) :
    LinearBound early Y l r (earlyMu n k f g) := by
  apply early_bound (earlyMu_pos ..)
  intro s hs
  obtain ⟨t,ht,hk,hf,hg⟩ := d.eval s ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩
  refine early_rows_of_bounds (Km := (floorp n k:ℝ)/(grid:ℝ))
    (K := cap n k 0) (F := cap n f 0) (G := cap n g 0) ?_ ?_ ?_ ?_ ?_ le_rfl
  · exact div_nonneg (by exact_mod_cast floorp_nonneg n k) grid_pos.le
  · rw [hk]
    exact lower d.dk ht grid_pos
  · rw [hk]
    exact unshifted d.dk ht grid_pos
  · rw [hf]
    exact unshifted d.df ht grid_pos
  · rw [hg]
    exact unshifted d.dg ht grid_pos

theorem late_on {α : ℝ} (H : Root seedW α) {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) :
    LinearBound (late H) Y l r (lateMu n k f g) := by
  apply late_bound H (lateMu_pos ..)
  intro s hs
  obtain ⟨t,ht,hk,hf,hg⟩ := d.eval s ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩
  refine late_rows_of_bounds (K := cap n k 0) (U := cap n k grid)
    (F := cap n f (grid/2)) (G := cap n g (-omegaInt)) ?_ ?_ ?_ ?_ le_rfl
  · rw [hk]
    exact unshifted d.dk ht grid_pos
  · have h := upper d.dk ht grid_pos grid
    rw [div_self grid_pos.ne'] at h
    rw [hk]
    exact h
  · have h := upper d.df ht grid_pos (grid/2)
    rw [show ((grid/2 : ℤ):ℝ)/(grid:ℝ) = 1/2 by norm_num [grid]] at h
    rw [hf]
    exact h
  · have h := upper d.dg ht grid_pos (-omegaInt)
    rw [show ((-omegaInt:ℤ):ℝ)/(grid:ℝ) = -seedW by norm_num [omegaInt,grid,seedW],
      sub_neg_eq_add] at h
    rw [hg]
    exact h

end Segment
end LengthGrowth.RotatingFront.Short.Signed
#print axioms LengthGrowth.RotatingFront.Short.Signed.Segment.early_on
#print axioms LengthGrowth.RotatingFront.Short.Signed.Segment.late_on
