import Migration.InitialMeanFast
import Migration.ScalarIntegrals

open Polynomial
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open ExactInitial.Packed
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- Round division by 2^m to the nearest integer, rounding ties upward.
Arithmetic shifts also implement floor division on negative integers. -/
def nearestShift (m : ℕ) (v : ℤ) : ℤ :=
  (2*v + ((1:ℤ) <<< m)) >>> (m+1)

/-- Read a signed radix digit with a constant number of shifts. -/
def digit (w n : ℕ) (v : ℤ) : ℤ :=
  let q := nearestShift (w*n) v
  q - (nearestShift w q <<< w)

theorem nearestShift_eq {m : ℕ} {v q : ℤ} (h : 2*|v-2^m*q| < 2^m) :
    nearestShift m v = q := by
  rw [nearestShift,Int.shiftLeft_eq,one_mul,Int.shiftRight_eq_div_pow]
  push_cast
  have hp : (0:ℤ) < 2^(m+1) := by positivity
  apply le_antisymm
  · rw [Int.le_iff_lt_add_one,Int.ediv_lt_iff_lt_mul hp,pow_succ]
    linarith only [h,le_abs_self (v-2^m*q)]
  · rw [Int.le_ediv_iff_mul_le hp,pow_succ]
    linarith only [h,neg_le_abs (v-2^m*q)]

/-- Discarding the n lowest coefficients introduces less than half
a unit at offset n. The induction uses Euclidean division by X and
does not occur in the digit computation. -/
private theorem packed_remainder (B : ℤ) (hb : 0 < B) (n : ℕ) (p : ℤ[X])
    (small : ∀ j, 2*|p.coeff j| < B) :
    ∃ r : ℤ, 2*|p.eval B - B^n*(B*r + p.coeff n)| < B^n := by
  have eq := congrArg (eval B) (p.X_mul_divX_add)
  rw [eval_add,eval_mul,eval_X,eval_C] at eq
  induction n generalizing p with
  | zero =>
    refine ⟨p.divX.eval B,?_⟩
    rw [pow_zero,one_mul,eq,sub_self,abs_zero,mul_zero]
    norm_num
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih p.divX (fun j => by simpa only [coeff_divX] using small (j+1))
      (by simpa only [eval_add,eval_mul,eval_X,eval_C] using
        congrArg (eval B) (p.divX.X_mul_divX_add))
    rw [coeff_divX] at hr
    let z := B*r + p.coeff (n+1)
    let d := p.divX.eval B - B^n*z
    have h₁ : 2*|d| + 1 ≤ B^n := Int.add_one_le_of_lt hr
    have h₂ := mul_le_mul_of_nonneg_left h₁ hb.le
    refine ⟨r,?_⟩
    change 2*|p.eval B - B^(n+1)*z| < B^(n+1)
    have de : p.eval B - B^(n+1)*z = B*d + p.coeff 0 := by
      rw [← eq,pow_succ]
      unfold d
      ring
    rw [de,pow_succ]
    have h₃ := abs_add_le (B*d) (p.coeff 0)
    rw [abs_mul,abs_of_pos hb] at h₃
    linarith only [h₂,h₃,small 0]

theorem digit_coeff (w n : ℕ) (e : Expr) (hw : 2 ≤ w)
    (h : 4*(summary w e).cap < 2^w) :
    digit w n (summary w e).val = e.poly.coeff n := by
  have hb : (0:ℤ) < 2^w :=
    lt_of_lt_of_le (by norm_num : (0:ℤ) < 2^2) (pow_le_pow_right₀ (by norm_num) hw)
  have small (j : ℕ) : 2*|e.poly.coeff j| < (2:ℤ)^w := by
    change 4*e.bounds.2 < 2^w at h
    have hn : 2*(e.poly.coeff j).natAbs < 2^w := by
      have hc := e.bounded.coeff_le j
      omega
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  obtain ⟨r,hr⟩ := packed_remainder _ hb n e.poly small
  rw [← pow_mul] at hr
  have hv : (summary w e).val = e.poly.eval ((2:ℤ)^w) :=
    (e.bitPack_eq w).trans (e.pack_eq _).symm
  have upper := nearestShift_eq (v := (2:ℤ)^w*r + e.poly.coeff n) (q:=r) (m:=w)
    (by rw [add_sub_cancel_left]; exact small n)
  rw [hv]
  unfold digit
  dsimp only
  rw [nearestShift_eq hr,upper,Int.shiftLeft_eq]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.nearestShift_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.digit_coeff
