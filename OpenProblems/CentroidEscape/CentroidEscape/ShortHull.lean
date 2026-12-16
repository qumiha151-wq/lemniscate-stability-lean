import CentroidEscape.ShortPolynomial

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Row
def size : Row → ℕ
  | [] => 0
  | a::r => a.natAbs+size r

/-- The leading three coefficients are enclosed using the quadratic
    Bernstein basis on [-1,1]. The tail just costs its absolute sum. -/
def bound : Row → ℕ
  | a::b::c::r => max (a-c).natAbs ((a+c).natAbs+b.natAbs) + size r
  | p => size p

theorem abs_int (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem rough (r : Row) {x : ℝ} (hx : |x| ≤ 1) : |val r x| ≤ (size r:ℝ) := by
  induction r with
  | nil => simp [val,size]
  | cons a l ih =>
    rw [val,size,Nat.cast_add,abs_int]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

theorem quad (a b c x : ℝ) (h : |x| ≤ 1) :
    |a+x*(b+x*c)| ≤ max |a-c| (|a+c|+|b|) := by
  let t := (1+x^2)/2
  have ht : |x| ≤ t := by
    unfold t
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have hp : 0 ≤ t := le_trans (abs_nonneg _) ht
  have hn : 0 ≤ 1-t := by
    unfold t
    nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
  let K := max |a-c| (|a+c|+|b|)
  calc
    _ = |(1-t)*(a-c)+(t*(a+c)+x*b)| := by congr 1; unfold t; ring
    _ ≤ |(1-t)*(a-c)|+(|t*(a+c)|+|x*b|) :=
      (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))
    _ ≤ (1-t)*K+t*K := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hp]
      refine add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hn) ?_
      have e := mul_le_mul_of_nonneg_right ht (abs_nonneg b)
      exact (add_le_add le_rfl e).trans (by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
    _ = K := by ring

theorem range (r : Row) {x : ℝ} (h : |x| ≤ 1) :
    |val r x| ≤ (bound r:ℝ) := by
  match r with
  | [] => exact rough _ h
  | [_] => exact rough _ h
  | [_,_] => exact rough _ h
  | a::b::c::t =>
    rw [bound,Nat.cast_add,Nat.cast_max,Nat.cast_add,abs_int,abs_int,abs_int,Int.cast_add,
      Int.cast_sub, val,val,val,show (a:ℝ)+x*(b+x*(c+x*val t x))=
        ((a:ℝ)+x*(b+x*c))+x^3*val t x by ring]
    refine (abs_add_le ..).trans (add_le_add (quad _ _ _ _ h) ?_)
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) h)).trans (rough _ h)

end Row

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Row.range
