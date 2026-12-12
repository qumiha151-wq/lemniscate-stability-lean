import Migration.FourierDigitPartition
import Migration.FourierIntegerLiteral

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Lean Meta Elab Term

elab "closedNat% " t:term:max : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let n ← unsafe evalExpr Nat (mkConst ``Nat) (← instantiateMVars e)
  return mkRawNatLit n

private theorem bias_encoded (b d : ℕ) (hb : 0<b) :
    bias b d=encoded (radix b) (2^d) (fun _=>offset b) := by
  have big : 1<radix b := Nat.one_lt_pow (by omega) (by decide)
  have geom:=geom_sum_mul_of_one_le big.le (2^d)
  unfold bias
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  change offset b*((radix b)^(2^d)-1)/(radix b-1)=_
  rw [←geom,←Nat.mul_assoc,Nat.mul_div_cancel _ (by omega : 0<radix b-1)]
  simp only [encoded,Finset.mul_sum]

theorem bias_double (b d : ℕ) (hb : 0<b) :
    bias b (d+1)=bias b d+(bias b d <<< (b*2^d)) := by
  simp only [bias_encoded b _ hb,encoded,pow_succ (2:ℕ) d,mul_two,Finset.sum_range_add,
    Nat.shiftLeft_eq]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,show 2^(b*2^d)=radix b^(2^d) by simp [radix,pow_mul]]
  ring

def lowMask (b d : ℕ) (bb child : ℕ) (z : ℤ) : ℤ :=
  Int.ofNat ((z+bb).toNat &&& (((1:ℕ) <<< (b*2^d))-1))-child
def highMask (b d : ℕ) (bb child : ℕ) (z : ℤ) : ℤ :=
  Int.ofNat ((z+bb).toNat >>> (b*2^d))-child

theorem low_mask_eq (b d : ℕ) (z : ℤ) :
    lowPart b d z=lowMask b d (bias b (d+1)) (bias b d) z := by
  simp [lowPart,lowMask,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod]
theorem high_mask_eq (b d : ℕ) (z : ℤ) :
    highPart b d z=highMask b d (bias b (d+1)) (bias b d) z := rfl
end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.bias_double
