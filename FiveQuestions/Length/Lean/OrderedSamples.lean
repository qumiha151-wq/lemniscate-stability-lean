module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! An ordered list has at most one selected group straddling a cut.
The score hypotheses below concern individual lists, with no restriction
on the configurations or the position of the inserted point. -/
public noncomputable section
open Finset
namespace FiveQuestions.OrderedSamples

/-- The sum with n left or right neighbours available. The first
index is the number of neighbours to the left of the insertion. -/
def row (F : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, F i (n-i)

/-- The crossing contribution with the two independent lists subtracted. -/
def gap (F : ℕ → ℕ → ℝ) (L R : ℕ → ℝ) (n : ℕ) : ℝ :=
  row (fun i j => F i j - L i - R j) n

/-- The first sum includes both end insertions. The old sum drops
the term with no left neighbour and already omits the right endpoint. -/
def increment (F G : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (n+1), G i (n-i)) - (row F (n+1) - F 0 (n+1))

theorem gap_bounds {F : ℕ → ℕ → ℝ} {L R : ℕ → ℝ} {C : ℝ}
    (h : ∀ i j, L i + R j ≤ F i j ∧ F i j ≤ L i + R j + C)
    (n : ℕ) : 0 ≤ gap F L R n ∧ gap F L R n ≤ (n : ℝ) * C := by
  unfold gap row
  constructor
  · exact sum_nonneg (fun i _ => by linarith only [(h i (n-i)).1])
  · calc
      _ ≤ ∑ _i ∈ range n, C := sum_le_sum (fun i _ => by
        linarith only [(h i (n-i)).2])
      _ = _ := by simp

theorem row_step (F : ℕ → ℕ → ℝ) (L R : ℕ → ℝ) (n : ℕ) :
    row F (n+1) - gap F L R (n+1) =
      row F n - gap F L R n + L n + R (n+1) := by
  have hr : (∑ i ∈ range (n+1), R (n+1-i)) =
        (∑ i ∈ range n, R (n-i)) + R (n+1) := by
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
  unfold gap row
  simp only [sum_sub_distrib]
  rw [hr,sum_range_succ L]
  ring

theorem single_cut {F G : ℕ → ℕ → ℝ} {L R : ℕ → ℝ}
    (hl : ∀ n, F n 0 = L n) (hr : ∀ n, F 0 n = R n)
    (h : ∀ i j, F i j ≤ G i j) (n : ℕ) :
    gap F L R n - gap F L R (n+1) ≤ increment F G n := by
  have hs : row F n + L n ≤ ∑ i ∈ range (n+1), G i (n-i) := by
    calc
      _ = ∑ i ∈ range (n+1), F i (n-i) := by
        rw [sum_range_succ, Nat.sub_self, hl]
        rfl
      _ ≤ _ := sum_le_sum fun i _ => h i (n-i)
  unfold increment
  rw [hr]
  linarith only [hs, row_step F L R n]

theorem telescope {B D : ℕ → ℝ} (h : ∀ n, B n - B (n+1) ≤ D n)
    (n k : ℕ) : B n - B (n+k) ≤ ∑ i ∈ range k, D (n+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith only [ih, h (n+k)]

/-- The loss of score caused by insertion is at worst linear in N
even though the total normalization is quadratic. -/
theorem insertion {F G : ℕ → ℕ → ℝ} {L R : ℕ → ℝ} {C : ℝ}
    (hl : ∀ n, F n 0 = L n) (hr : ∀ n, F 0 n = R n)
    (hc : ∀ i j, L i + R j ≤ F i j ∧ F i j ≤ L i + R j + C)
    (h : ∀ i j, F i j ≤ G i j) (k : ℕ) :
    -(2 * (k+1) : ℝ) * C ≤ ∑ i ∈ range (k+2), increment F G (k+i) := by
  have hh := telescope (single_cut hl hr h) k (k+2)
  have hu := (gap_bounds hc (k+(k+2))).2
  simp only [Nat.cast_add, Nat.cast_ofNat] at hu
  linarith only [hh,hu,(gap_bounds hc k).1]

theorem normalized_loss {C w : ℝ} {N : ℕ} (hn : 0 < N)
    (h : -(2*N : ℝ)*C ≤ w) :
    -(2*C) ≤ w / (N:ℝ) := by
  rw [le_div_iff₀ (show 0 < (N:ℝ) by positivity)]
  linarith

#print axioms gap_bounds
#print axioms row_step
#print axioms single_cut
#print axioms telescope
#print axioms insertion
#print axioms normalized_loss
end FiveQuestions.OrderedSamples
