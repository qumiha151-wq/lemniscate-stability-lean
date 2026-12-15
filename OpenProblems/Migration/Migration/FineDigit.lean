import Migration.RibbonFinal
import Migration.EnergyDigit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Polynomial Laurent

private theorem middle {b : ℤ} (hb : 0 < b) (p : ℤ[X]) (n : ℕ)
    (cap : ∀ j, 2*|p.coeff j| < b) :
    ∃ y : ℤ, 2*|p.eval b - (p.coeff n + y*b)*b^n| < b^n := by
  induction n generalizing p with
  | zero =>
    refine ⟨p.divX.eval b,?_⟩
    have e := congrArg (eval b) (p.X_mul_divX_add)
    rw [Polynomial.eval_add,Polynomial.eval_mul,eval_X,eval_C] at e
    rw [← e,pow_zero,mul_one,mul_comm b,add_comm,sub_self]
    norm_num
  | succ n ih =>
    obtain ⟨y,t⟩ := ih p.divX (fun j => by rw [coeff_divX];exact cap _)
    rw [coeff_divX] at t
    refine ⟨y,?_⟩
    have e := congrArg (eval b) (p.X_mul_divX_add)
    rw [Polynomial.eval_add,Polynomial.eval_mul,eval_X,eval_C] at e
    rw [←e,pow_succ,show b*p.divX.eval b + p.coeff 0 -
      (p.coeff (n+1)+y*b)*(b^n*b) =
      (p.divX.eval b-(p.coeff (n+1)+y*b)*b^n)*b + p.coeff 0 by ring]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num))
    rw [abs_mul,abs_of_pos hb]
    have r : 2*|p.divX.eval b-(p.coeff (n+1)+y*b)*b^n|+1 ≤ b^n := by omega
    linarith only [mul_le_mul_of_nonneg_right r hb.le,cap 0]

/-- Read a signed coefficient by rounding to the nearest block
boundary and then centering the residue. -/
def middleDigit (w n : ℕ) (a : ℤ) : ℤ :=
  let t := EnergyDigit.read w n a
  if 2*t < (1:ℤ) <<< w then t else t-((1:ℤ) <<< w)

theorem recover (w n : ℕ) (p : Expr) (b : 2*(summary w p).cap < 2^w) :
    middleDigit w n (summary w p).val = p.poly.coeff n := by
  have t (i : ℕ) : 2*|p.poly.coeff i| < (2:ℤ)^w := by
    have a := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (p.bounded.coeff_le i)) b
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs] using (Nat.cast_lt (α:=ℤ)).mpr a
  obtain ⟨y,h⟩ := middle (by positivity : (0:ℤ) < 2^w) p.poly n t
  rw [summary,Expr.bitPack_eq,←Expr.pack_eq]
  change middleDigit w n (p.poly.eval ((2:ℤ)^w)) = _
  have r := t n
  have r₁ := le_abs_self (p.poly.coeff n)
  have r₂ := neg_le_abs (p.poly.coeff n)
  simp only [middleDigit,Int.shiftLeft_eq,one_mul]
  split_ifs with hx
  all_goals
    by_cases g : 0 ≤ p.poly.coeff n
    · have v := EnergyDigit.read_eq (w:=w) (k:=n) (y:=y) g (by omega) h
      omega
    · have d : p.poly.coeff n+y*2^w = p.poly.coeff n+2^w+(y-1)*2^w := by ring
      rw [d] at h
      have v := EnergyDigit.read_eq (w:=w) (k:=n) (y:=y-1) (t:=p.poly.coeff n+2^w)
        (by omega) (by omega) h
      omega

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.recover
