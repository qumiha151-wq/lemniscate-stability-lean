import CentroidEscape.WeightedField

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- The evaluation and its height keep ordinary integer polynomials small enough
    for a balanced base expansion. No dependence on a degree bound. -/
def base : ℤ := 2^570

inductive Digits (x : ℝ) : ℤ → ℝ → ℕ → Prop where
  | empty {h : ℕ} : Digits x 0 0 h
  | push {a : ℤ} {b : ℝ} {h n : ℕ} (c : ℤ) (t : Digits x a b h) (size : c.natAbs+h ≤ n) :
      Digits x (c+base*a) ((c:ℝ)+x*b) n

namespace Digits
variable {x : ℝ} {a u : ℤ} {b v : ℝ} {m n : ℕ}

theorem relax (p : Digits x a b m) (s : m ≤ n) : Digits x a b n := by
  cases p with
  | empty => exact empty
  | push c t h => exact push c t (h.trans s)

theorem literal (z : ℤ) : Digits x z z z.natAbs := by
  simpa using push z (empty (x := x) (h := 0)) (le_refl _)

theorem shift (p : Digits x a b m) : Digits x (base*a) (x*b) m := by
  simpa using push 0 p (show Int.natAbs 0+m ≤ m by simp)

theorem neg (p : Digits x a b m) : Digits x (-a) (-b) m := by
  induction p with
  | empty => simp only [neg_zero]; exact empty
  | @push a b h n c _ g ih =>
    convert push (-c) ih (show (-c).natAbs+h ≤ n by simpa using g) using 1
    · ring
    · push_cast; ring

theorem add (p : Digits x a b m) (q : Digits x u v n) :
    Digits x (a+u) (b+v) (m+n) := by
  induction p generalizing u v n with
  | @empty h =>
    rw [zero_add,zero_add]
    exact q.relax (Nat.le_add_left ..)
  | @push a b h m c t g ih =>
    cases q with
    | @empty n =>
      rw [add_zero,add_zero]
      exact push c t (g.trans (Nat.le_add_right ..))
    | @push u v l n d t' g' =>
      have f : (c+d).natAbs+(h+l) ≤ m+n := by
        have r := Int.natAbs_add_le c d
        omega
      convert push (c+d) (ih t') f using 1
      · ring
      · push_cast; ring

theorem sub (p : Digits x a b m) (q : Digits x u v n) :
    Digits x (a-u) (b-v) (m+n) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact p.add q.neg

theorem scale (z : ℤ) (p : Digits x a b m) :
    Digits x (z*a) ((z:ℝ)*b) (z.natAbs*m) := by
  induction p with
  | empty => rw [mul_zero,mul_zero]; exact empty
  | @push a b h n c _ g ih =>
    have f : (z*c).natAbs + z.natAbs*h ≤ z.natAbs*n := by
      rw [Int.natAbs_mul,← Nat.mul_add]; exact Nat.mul_le_mul_left _ g
    convert push (z*c) ih f using 1
    · ring
    · push_cast; ring

theorem mul (p : Digits x a b m) (q : Digits x u v n) :
    Digits x (a*u) (b*v) (m*n) := by
  induction p with
  | empty => rw [zero_mul,zero_mul]; exact empty
  | @push a b h m c _ g ih =>
    have f : c.natAbs*n+h*n ≤ m*n := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ g
    convert ((q.scale c).add ih.shift).relax f using 1 <;> ring
end Digits

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Digits.add
#print axioms CentroidEscape.Short.Digits.mul
