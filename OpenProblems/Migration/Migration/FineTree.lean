import Migration.FineDigit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def sq (P : Pair) : ℕ → Pair
  | 0 => P
  | d+1 => let v := sq P d; pairMul v v

/-- Binary splitting with aligned Laurent supports. -/
def tree (b : ℕ) (P : Pair) (c : ℕ → ℤ) : ℕ → ℕ → Pair
  | 0,j => pairScalar (c j)
  | d+1,j => pairAdd (pairShift (b*2^d) (tree b P c d j))
      (pairMul (sq P d) (tree b P c d (j+2^d)))

theorem eval_sq (b : ℕ) (P : Pair) (x : ℝ) (d : ℕ) :
    evalAt (-((b*2^d:ℕ):ℤ)) (sq P d) x = evalAt (-(b:ℤ)) P x ^ (2^d) := by
  induction d with
  | zero => simp [sq]
  | succ d ih =>
    rw [sq,eval_mul (show -((b*2^(d+1):ℕ):ℤ) =
      -((b*2^d:ℕ):ℤ) + -((b*2^d:ℕ):ℤ) by rw [pow_succ,←mul_assoc];omega),
      ih,pow_succ (2:ℕ),pow_mul,pow_two]

def left (b d : ℕ) : ℤ := -((b:ℤ)*(2^d-1))

theorem eval_tree (b : ℕ) (P : Pair) (c : ℕ → ℤ) (x : ℝ) (d j : ℕ) :
    evalAt (left b d) (tree b P c d j) x =
      ∑ l ∈ Finset.range (2^d), (c (j+l):ℂ)*evalAt (-(b:ℤ)) P x ^ l := by
  induction d generalizing j with
  | zero => simp [tree,left,eval_scalar]
  | succ d ih =>
    have s : left b (d+1) + ((b*2^d:ℕ):ℤ) = left b d := by
      unfold left
      push_cast
      ring
    rw [tree,eval_add,eval_shift s,eval_mul (show left b (d+1) =
      -((b*2^d:ℕ):ℤ)+left b d by omega),eval_sq,ih,ih,
      pow_succ (2:ℕ),mul_two,Finset.sum_range_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_assoc j,pow_add]
    ring

def sqFast (P : StatsPair) : ℕ → StatsPair
  | 0 => P
  | d+1 => let v := sqFast P d; timesPair v v

def fast (w b : ℕ) (P : StatsPair) (c : ℕ → ℤ) : ℕ → ℕ → StatsPair
  | 0,j => (Stats.scalar (c j),Stats.scalar 0)
  | d+1,j => plusPair (shiftPair w (b*2^d) (fast w b P c d j))
      (timesPair (sqFast P d) (fast w b P c d (j+2^d)))

theorem stats_mul (w : ℕ) (P Q : Pair) :
    summaryPair w (pairMul P Q) = timesPair (summaryPair w P) (summaryPair w Q) := rfl

theorem stats_sq (w : ℕ) (P : Pair) (d : ℕ) :
    summaryPair w (sq P d) = sqFast (summaryPair w P) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sq,stats_mul,ih,sqFast]

theorem stats_tree (w b : ℕ) (P : Pair) (c : ℕ → ℤ) (d j : ℕ) :
    summaryPair w (tree b P c d j) = fast w b (summaryPair w P) c d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    have a (p q : Pair) : summaryPair w (pairAdd p q) = plusPair (summaryPair w p) (summaryPair w q) := rfl
    have t (n : ℕ) (p : Pair) : summaryPair w (pairShift n p) = shiftPair w n (summaryPair w p) := rfl
    rw [tree,a,t,stats_mul,stats_sq,ih,ih,fast]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.eval_tree
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.stats_tree
