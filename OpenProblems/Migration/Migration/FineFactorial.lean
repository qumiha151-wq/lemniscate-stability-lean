import Migration.FineTree

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def scale (D N : ℕ) := N.factorial * D^N
def weight (D N j : ℕ) : ℤ := ((N.factorial / j.factorial * D^(N-j) : ℕ):ℤ)

def trunc (n : ℕ) (x : ℝ) := ∑ l ∈ Finset.range n, ((x:ℂ)*Complex.I)^l/(l.factorial:ℂ)

theorem weight_id {D N j : ℕ} (h : j ≤ N) (z : ℂ) :
    (weight D N j:ℂ)*((D:ℂ)*z)^j = (scale D N:ℂ)*(z^j/(j.factorial:ℂ)) := by
  have e : (N.factorial/j.factorial*D^(N-j))*D^j*j.factorial = scale D N := by
    rw [mul_assoc _ (D^(N-j)),←pow_add,Nat.sub_add_cancel h,mul_right_comm,
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial h),scale]
  rw [mul_pow,←mul_div_assoc,eq_div_iff (by exact_mod_cast (Nat.factorial_pos j).ne')]
  have c := congrArg (Nat.cast (R:=ℂ)) e
  rw [weight]
  rw [Int.cast_natCast]
  simp only [Nat.cast_mul,Nat.cast_pow] at c ⊢
  linear_combination (z^j)*c

theorem scaled {b D d : ℕ} {P : Pair} {x y : ℝ}
    (h : evalAt (-(b:ℤ)) P x = (D:ℂ)*((y:ℂ)*Complex.I)) :
    evalAt (left b d) (tree b P (weight D (2^d-1)) d 0) x =
      (scale D (2^d-1):ℂ)*trunc (2^d) y := by
  rw [eval_tree,trunc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.zero_add,h]
  exact weight_id (by have w := Finset.mem_range.mp hi; omega) _

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.weight_id
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.scaled
