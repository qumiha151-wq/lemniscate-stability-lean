import Migration.CrossRaw226
import Mathlib.Algebra.Ring.GeomSum

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

def radix (bits : ℕ) : ℕ := 2^bits
def offset (bits : ℕ) : ℕ := 2^(bits-1)
def encoded (b n : ℕ) (a : ℕ→ℕ) : ℕ := ∑ i∈Finset.range n,a i*b^i

private theorem shift_one (i : ℕ) : (1:ℕ) <<< i=2^i := by
  simp [Nat.shiftLeft_eq]

private theorem encoded_lt (b n : ℕ) (a : ℕ→ℕ)
    (ha : ∀i<n,a i<b) : encoded b n a<b^n := by
  induction n with
  | zero => simp [encoded]
  | succ n ih =>
    have p:=ih (fun i hi=>ha i (by omega))
    have q:=ha n (by omega)
    change ∑ i∈Finset.range (n+1),a i*b^i<b^(n+1)
    rw [Finset.sum_range_succ,pow_succ]
    change encoded b n a+a n*b^n<b^n*b
    calc _ < b^n+a n*b^n := Nat.add_lt_add_right p _
         _ = (a n+1)*b^n := by ring
         _ ≤ b^n*b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ q

private theorem encoded_add (b n m : ℕ) (a : ℕ→ℕ) :
    encoded b (n+m) a=encoded b n a+encoded b m (fun i=>a (n+i))*b^n := by
  simp only [encoded,Finset.sum_range_add,Finset.sum_mul,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem readNorm_encoded (bits d : ℕ) (a : ℕ→ℕ) (h : ∀i<2^d,a i<radix bits) :
    readNorm bits d (encoded (radix bits) (2^d) a)=
      ∑ i∈Finset.range (2^d),((a i:ℤ)-(offset bits:ℤ)).natAbs := by
  induction d generalizing a with
  | zero => simp [readNorm,encoded,offset,shift_one]
  | succ d ih =>
    let N := 2^d
    have cnt : 2^(d+1)=N+N := by dsimp [N]; ring
    have h₀ : ∀i<N,a i<radix bits := fun i hi=>h i (by rw [cnt]; omega)
    have h₁ : ∀i<N,a (N+i)<radix bits := fun i hi=>h _ (by rw [cnt]; omega)
    have low := encoded_lt (radix bits) N _ h₀
    have powBase : 2^(bits*2^d)=(radix bits)^N := by rw [pow_mul]; rfl
    rw [readNorm,cnt,encoded_add,Finset.sum_range_add]
    simp only [shift_one,Nat.shiftRight_eq_div_pow,powBase,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt low,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt low),Nat.div_eq_of_lt low,
      Nat.zero_add]
    exact congrArg₂ (·+·) (ih a h₀) (ih (fun i=>a (N+i)) h₁)

private theorem bias_sum (bits d : ℕ) (hb : 0<bits) :
    bias bits d=∑ i∈Finset.range (2^d),offset bits*(radix bits)^i := by
  have big : 1<radix bits := Nat.one_lt_pow (by omega) (by decide)
  have geom := geom_sum_mul_of_one_le (Nat.le_of_lt big) (2^d)
  unfold bias
  simp only [shift_one, pow_mul]
  change offset bits*((radix bits)^(2^d)-1)/(radix bits-1)=_
  rw [←geom, ←Nat.mul_assoc,Nat.mul_div_cancel _ (by omega : 0<radix bits-1),Finset.mul_sum]

/-- From a signed coefficient polynomial evaluated at the integer radix,
the divide-and-conquer readout returns the exact sum of the absolute
coefficients, including negative coefficients and terminal zero slots. -/
theorem norm_eq_sum (bits d : ℕ) (hb : 0<bits) (z : ℤ) (c : ℕ→ℤ)
    (packed : z=∑ i∈Finset.range (2^d),c i*(radix bits:ℤ)^i)
    (bounds : ∀i<2^d, 0≤c i+(offset bits:ℤ) ∧ c i+(offset bits:ℤ)<(radix bits:ℤ)) :
    norm bits d z=∑ i∈Finset.range (2^d),(c i).natAbs := by
  let a := fun i=>(c i+(offset bits:ℤ)).toNat
  have castA (i) (hi : i<2^d) : (a i:ℤ)=c i+offset bits := Int.toNat_of_nonneg (bounds i hi).1
  have boundA (i) (hi : i<2^d) : a i<radix bits := by
    have h : (a i:ℤ)<radix bits := by rw [castA i hi]; exact (bounds i hi).2
    exact_mod_cast h
  have signed : z+(bias bits d:ℤ)=(encoded (radix bits) (2^d) a:ℤ) := by
    rw [packed,bias_sum bits d hb,encoded]
    push_cast
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [castA i (Finset.mem_range.mp hi), add_mul]
  unfold norm
  rw [signed,Int.toNat_natCast,readNorm_encoded bits d a boundA]
  apply Finset.sum_congr rfl
  intro i hi
  rw [castA i (Finset.mem_range.mp hi),add_sub_cancel_right]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.readNorm_encoded
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.norm_eq_sum
