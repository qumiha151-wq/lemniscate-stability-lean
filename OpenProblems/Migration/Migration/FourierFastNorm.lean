import Migration.FourierDigitMask
import Mathlib.Data.Nat.ModEq

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

private theorem radix_double {b : ℕ} (hb : 0<b) : radix b=2*offset b := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  simp [radix,offset,pow_succ,mul_comm]

private theorem bias_as_encoded (b d : ℕ) (hb : 0<b) :
    bias b d=encoded (radix b) (2^d) (fun _=>offset b) := by
  have big : 1<radix b := Nat.one_lt_pow (by omega) (by decide)
  have geom:=geom_sum_mul_of_one_le big.le (2^d)
  unfold bias
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  change offset b*((radix b)^(2^d)-1)/(radix b-1)=_
  rw [←geom,←Nat.mul_assoc,Nat.mul_div_cancel _ (by omega : 0<radix b-1)]
  simp only [encoded,Finset.mul_sum]

private theorem encoded_exists {B : ℕ} (hB : 0<B) (n v : ℕ) (bound : v<B^n) :
    ∃a : ℕ→ℕ, (∀i<n,a i<B) ∧ encoded B n a=v := by
  induction n generalizing v with
  | zero => refine ⟨fun _=>0,by simp,?_⟩;simp [encoded] at *;omega
  | succ n ih =>
    have hp:=pow_pos hB n
    obtain ⟨a,ha,he⟩:=ih (v%(B^n)) (Nat.mod_lt _ hp)
    let f:=fun i=>if i=n then v/B^n else a i
    have lo : encoded B n f=encoded B n a := by
      unfold encoded
      apply Finset.sum_congr rfl
      intro i hi
      have hn : i≠n := Nat.ne_of_lt (Finset.mem_range.mp hi)
      simp [f,hn]
    have hq : v/B^n<B := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa only [pow_succ,mul_comm] using bound
    refine ⟨f,?_,?_⟩
    · intro i hi
      by_cases h : i=n
      · simpa only [f,if_pos h] using hq
      · simpa only [f,if_neg h] using ha i (by omega)
    · change ∑i∈Finset.range (n+1),f i*B^i=v
      rw [Finset.sum_range_succ]
      change encoded B n f+f n*B^n=v
      rw [lo,he]
      simpa only [f,if_true,mul_comm] using Nat.mod_add_div v (B^n)

private theorem encoded_mod (B n : ℕ) (hB : 1<B) (a : ℕ→ℕ) :
    encoded B n a ≡ ∑i∈Finset.range n,a i [MOD B-1] := by
  have h : B ≡ 1 [MOD B-1] :=
    ((Nat.modEq_iff_dvd' (show 1≤B by omega)).2 (dvd_refl _)).symm
  induction n with
  | zero => simp [encoded,Nat.ModEq]
  | succ n ih =>
    change ∑i∈Finset.range (n+1),a i*B^i ≡ _ [MOD B-1]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    apply ih.add
    simpa only [one_pow,mul_one] using (h.pow n).mul_left (a n)

/-- The high bit in each biased digit selects the nonnegative coefficients.
The resulting integer is an ordinary position-wise encoding of absolute values. -/
def magnitudeWord (b d x : ℕ) : ℕ :=
  let H:=offset b
  let flags:=(x &&& bias b d)/H
  let selected:=x &&& ((radix b-1)*flags)
  (2*((selected:ℤ)-H*flags)-((x:ℤ)-bias b d)).toNat

theorem magnitudeWord_encoded (b d : ℕ) (hb : 0<b) (a : ℕ→ℕ)
    (ha : ∀i<2^d,a i<radix b) :
    magnitudeWord b d (encoded (radix b) (2^d) a)=
      encoded (radix b) (2^d) (fun i=>((a i:ℤ)-(offset b:ℤ)).natAbs) := by
  let m:=2^d
  let B:=radix b
  let H:=offset b
  let f:=fun i=>positiveDigit H (a i)
  let p:=fun i=>if H≤a i then a i else 0
  have hB : 1<B := Nat.one_lt_pow (by omega) (by decide)
  have flag := digit_mask b m hb a ha
  have ms (i) : (B-1)*f i<B := by
    dsimp only [f,positiveDigit]
    split <;> simp <;> omega
  have mask : encoded B m a &&& ((B-1)*encoded B m f)=encoded B m p := by
    rw [←encoded_scale,encoded_and _ _ _ _ ha (fun i _=>ms i)]
    unfold encoded
    apply Finset.sum_congr rfl
    intro i hi
    have small:=ha i (Finset.mem_range.mp hi)
    by_cases h : H≤a i
    · simp only [f,p,positiveDigit,if_pos h,mul_one]
      rw [show a i &&& (B-1)=a i from Nat.and_two_pow_sub_one_of_lt_two_pow small]
    · simp [f,p,positiveDigit,h]
  have key : 2*((encoded B m p:ℤ)-(H:ℤ)*encoded B m f)-
      ((encoded B m a:ℤ)-encoded B m (fun _=>H))=
        (encoded B m (fun i=>((a i:ℤ)-H).natAbs):ℤ) := by
    simp only [encoded,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f,p,positiveDigit]
    rw [Int.natCast_natAbs]
    by_cases h : H≤a i
    · have ht : (H:ℤ)≤a i := by exact_mod_cast h
      simp only [if_pos h,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr ht)]
      ring
    · have ht : (a i:ℤ)≤H := by exact_mod_cast le_of_not_ge h
      simp only [if_neg h,Nat.cast_zero,abs_of_nonpos (sub_nonpos.mpr ht)]
      ring
  dsimp only [magnitudeWord]
  rw [bias_as_encoded b d hb,flag]
  change (2*((encoded B m a &&& ((B-1)*encoded B m f):ℕ)-
    (H:ℤ)*encoded B m f)-((encoded B m a:ℤ)-encoded B m (fun _=>H))).toNat=_
  rw [mask,key,Int.toNat_natCast]

def fastNorm (b d : ℕ) (z : ℤ) : ℕ :=
  magnitudeWord b d ((z+(bias b d:ℤ)).toNat) % (radix b-1)

theorem norm_eq_fast (b d : ℕ) (hb : 0<b) (z : ℤ)
    (fits : (z+(bias b d:ℤ)).toNat<(radix b)^(2^d))
    (small : norm b d z<radix b-1) : norm b d z=fastNorm b d z := by
  have hB : 1<radix b := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨a,ha,he⟩:=encoded_exists (by omega : 0<radix b) (2^d) _ fits
  have eq:=readNorm_encoded b d a ha
  rw [he] at eq
  change norm b d z=_ at eq
  unfold fastNorm
  rw [←he,magnitudeWord_encoded b d hb a ha]
  have mod:=encoded_mod (radix b) (2^d) hB (fun i=>((a i:ℤ)-(offset b:ℤ)).natAbs)
  rw [←eq] at mod
  exact (Eq.trans mod (Nat.mod_eq_of_lt small)).symm

theorem read_fits_of_small (b d x : ℕ) (hb : 0<b) (h : readNorm b d x<offset b) :
    x<(radix b)^(2^d) := by
  induction d generalizing x with
  | zero =>
    have bound : ((x:ℤ)-(offset b:ℤ)).natAbs<offset b := by
      simpa only [readNorm,offset,Nat.shiftLeft_eq,one_mul] using h
    have upper : |(x:ℤ)-(offset b:ℤ)|<(offset b:ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast bound
    have upper' := (abs_lt.mp upper).2
    rw [pow_zero,pow_one,radix_double hb]
    omega
  | succ d ih =>
    let P:=(radix b)^(2^d)
    have hP : P=2^(b*2^d) := by simp only [P,radix,pow_mul]
    have hi : readNorm b d (x/P)<offset b := by
      rw [readNorm,Nat.shiftRight_eq_div_pow] at h
      rw [hP]
      omega
    have u:=ih _ hi
    have ppos : 0<P := by dsimp [P,radix];positivity
    have both : x<P*P := (Nat.div_lt_iff_lt_mul ppos).1 u
    simpa only [pow_succ (2:ℕ) d,mul_two,pow_add,P] using both

theorem norm_eq_fast_of_small (b d : ℕ) (hb : 0<b) (z : ℤ) (h : norm b d z<offset b) :
    norm b d z=fastNorm b d z := by
  apply norm_eq_fast b d hb z (read_fits_of_small b d _ hb h)
  rw [radix_double hb]
  have : 0<offset b := by unfold offset;positivity
  omega

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.norm_eq_fast
