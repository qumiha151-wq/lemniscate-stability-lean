import Migration.BalancedFourier

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

private theorem join_and (L u v x y : ℕ) (hu : u<2^L) (hx : x<2^L) :
    ((u+v*2^L) &&& (x+y*2^L))=(u &&& x)+(v &&& y)*2^L := by
  let z:=(u+v*2^L) &&& (x+y*2^L)
  have lo : z%2^L=u &&& x := by
    simp only [z,Nat.and_mod_two_pow,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hx]
  have hi : z/2^L=v &&& y := by
    simp only [z,Nat.and_div_two_pow,Nat.add_mul_div_right _ _ (by positivity : 0<2^L),
      Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hx,Nat.zero_add]
  have h:=Nat.mod_add_div z (2^L)
  rw [lo,hi,mul_comm] at h
  exact h.symm

theorem encoded_digits_lt (B n : ℕ) (a : ℕ→ℕ) (ha : ∀i<n,a i<B) :
    encoded B n a<B^n := by
  induction n with
  | zero => simp [encoded]
  | succ n ih =>
    have small:=ih (fun i hi=>ha i (by omega))
    have last:=ha n (by omega)
    change ∑ i∈Finset.range (n+1),a i*B^i<B^(n+1)
    rw [Finset.sum_range_succ,pow_succ]
    change encoded B n a + a n*B^n < B^n*B
    calc _ < B^n+a n*B^n := Nat.add_lt_add_right small _
         _ = (a n+1)*B^n := by ring
         _ ≤ B^n*B := by rw [mul_comm];exact Nat.mul_le_mul_left _ last

theorem encoded_and (b n : ℕ) (a c : ℕ→ℕ)
    (ha : ∀i<n,a i<radix b) (hc : ∀i<n,c i<radix b) :
    encoded (radix b) n a &&& encoded (radix b) n c =
      encoded (radix b) n (fun i=>a i &&& c i) := by
  induction n with
  | zero => simp [encoded]
  | succ n ih =>
    have ha':=fun i (hi:i<n)=>ha i (by omega)
    have hc':=fun i (hi:i<n)=>hc i (by omega)
    have step (f : ℕ→ℕ) : encoded (radix b) (n+1) f=encoded (radix b) n f+f n*2^(b*n) := by
      simp only [encoded,Finset.sum_range_succ,radix,pow_mul]
    have lh:=encoded_digits_lt _ _ _ ha'
    have rh:=encoded_digits_lt _ _ _ hc'
    rw [step,step,step,join_and _ _ _ _ _ (by simpa only [pow_mul,radix] using lh)
      (by simpa only [pow_mul,radix] using rh),ih ha' hc']

theorem encoded_scale (B n m : ℕ) (a : ℕ→ℕ) :
    encoded B n (fun i=>m*a i) = m*encoded B n a := by
  simp only [encoded,Finset.mul_sum,mul_assoc]

private theorem and_half_bit (k x : ℕ) (hx : x<2^(k+1)) :
    x &&& 2^k=if 2^k≤x then 2^k else 0 := by
  by_cases h : 2^k≤x
  · rw [if_pos h]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases he : i=k
    · subst i
      simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx]
    · simp [Ne.symm he]
  · rw [if_neg h]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases he : i=k
    · subst i
      simp [Nat.testBit_lt_two_pow (lt_of_not_ge h)]
    · simp [Ne.symm he]

def positiveDigit (H u : ℕ) : ℕ := if H≤u then 1 else 0

theorem digit_mask (b n : ℕ) (hb : 0<b) (a : ℕ→ℕ) (ha : ∀i<n,a i<radix b) :
    (encoded (radix b) n a &&& encoded (radix b) n (fun _=>offset b))/offset b =
      encoded (radix b) n (fun i=>positiveDigit (offset b) (a i)) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  have hH : offset (k+1)=2^k := by simp [offset]
  have hB : radix (k+1)=2^(k+1) := rfl
  have hlt : offset (k+1)<radix (k+1) := by
    rw [hH,hB,pow_succ]
    have hpos : 0<2^k := by positivity
    omega
  rw [encoded_and _ _ _ _ ha (fun _ _=>hlt)]
  have eq : encoded (radix (k+1)) n (fun i=>a i &&& offset (k+1))=
      encoded (radix (k+1)) n (fun i=>offset (k+1)*positiveDigit (offset (k+1)) (a i)) := by
    unfold encoded
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [hH,and_half_bit _ _ (ha i (Finset.mem_range.mp hi))]
    by_cases h : 2^k≤a i <;> simp [h,positiveDigit]
  rw [eq,encoded_scale,Nat.mul_div_cancel_left _ (by rw [hH];positivity)]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.digit_mask
