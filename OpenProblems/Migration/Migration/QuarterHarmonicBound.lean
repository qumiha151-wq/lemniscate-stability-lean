import Migration.QuarterPhysicalResidual

/-! Estimates for the zero-mean primitive in the Wiener norm of paths.
Only the low part of the harmonic sum is needed. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private def harmonics : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonics n + 1/((n:ℝ)+1)

private theorem sum_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ‖primitiveSymbol n‖) = 2*harmonics N := by
  induction N with
  | zero => simp [harmonics,primitiveSymbol]
  | succ n ih =>
    have split : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
        insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Finset.Icc (-(n:ℤ)) (n:ℤ))) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [split,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),ih,harmonics]
    simp only [primitiveSymbol,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_inv,Int.cast_neg,abs_neg,Int.cast_natCast]
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ))]
    push_cast
    ring

private def upperSum : ℕ → ℕ
  | 0 => 0
  | n+1 => upperSum n + (100000/(n+1)+1)

private theorem upper_bound (n : ℕ) : harmonics n*100000 ≤ (upperSum n:ℝ) := by
  induction n with
  | zero => simp [harmonics,upperSum]
  | succ n ih =>
    have div : 100000 ≤ (100000/(n+1)+1)*(n+1) := by
      have h := Nat.div_add_mod 100000 (n+1)
      have m := Nat.mod_lt 100000 (show 0<n+1 by omega)
      rw [add_mul,one_mul,mul_comm]
      omega
    rw [harmonics,upperSum,Nat.cast_add,add_mul]
    apply add_le_add ih
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast div

theorem low_harmonic :
    (∑ n ∈ Finset.Icc (-127:ℤ) 127, ‖primitiveSymbol n‖) ≤ 11 := by
  have finite : 2*upperSum 127 ≤ 11*100000 := by decide +kernel
  have scaled : 2*(upperSum 127:ℝ) ≤ 11*100000 := by exact_mod_cast finite
  have small : 2*harmonics 127 ≤ 11 := by linarith only [upper_bound 127,scaled]
  have h := sum_harmonic 127
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  exact small

variable {h : ℝ}

def Flat (a : Spectrum h) (C : ℝ) : Prop := ∀ n, ‖a n‖ ≤ C

def Energy (a : Spectrum h) (B : ℝ) : Prop :=
  (∑' n, ‖a n‖^2) ≤ B

theorem prim_basic (a : Spectrum h) : ‖primitive a‖ ≤ ‖a‖ := multiplier_bound .. 

theorem harmonic_bound {a : Spectrum h} {C : ℝ} (ha : Flat a C) :
    ‖primitive a‖ ≤ 11*C + ‖a‖/128 := by
  let s := Finset.Icc (-127:ℤ) 127
  let f (n : ℤ) := if n ∈ s then ‖primitiveSymbol n‖ else 0
  have hs : HasSum f (∑ n ∈ s, ‖primitiveSymbol n‖) := by
    have e : HasSum f (∑ n ∈ s, f n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [f,hn])
    rw [Finset.sum_congr rfl (show ∀ n ∈ s, f n = ‖primitiveSymbol n‖ from
      fun n hn => by simp [f,hn])] at e
    exact e
  have point (n : ℤ) : ‖primitive a n‖ ≤ f n*C + ‖a n‖/128 := by
    change ‖primitiveSymbol n • a n‖ ≤ _
    rw [norm_smul]
    by_cases hn : n ∈ s
    · rw [show f n=‖primitiveSymbol n‖ by simp [f,hn]]
      exact (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have e : (128:ℤ) ≤ |n| := by
        unfold s at hn
        rw [Finset.mem_Icc] at hn
        have a := le_abs_self n
        have b := neg_le_abs n
        omega
      have e' : (128:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast e
      have m : ‖primitiveSymbol n‖ ≤ 1/128 := by
        simp only [primitiveSymbol,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
          Real.norm_eq_abs,abs_inv]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) e'
      rw [show f n=0 by simp [f,hn],zero_mul,zero_add]
      exact (mul_le_mul_of_nonneg_right m (norm_nonneg _)).trans_eq (by ring)
  have summ := (hs.mul_right C).add ((abs_summable a).hasSum.div_const 128)
  rw [←abs_total]
  apply ((abs_summable _).tsum_le_tsum point summ.summable).trans
  rw [summ.tsum_eq,abs_total]
  exact add_le_add (mul_le_mul_of_nonneg_right low_harmonic
    ((norm_nonneg _).trans (ha 0))) le_rfl

theorem flat_product {a : Spectrum h} {C : ℝ} (ha : Flat a C) (b : Spectrum h) :
    Flat (product a b) (C*‖b‖) := by
  intro n
  let e : ℤ ≃ ℤ := Equiv.subLeft n
  have sb : Summable fun k => ‖b (n-k)‖ := e.summable_iff.mpr (abs_summable b)
  have ub := sb.mul_left C
  have bound (k : ℤ) : ‖a k‖*‖b (n-k)‖ ≤ C*‖b (n-k)‖ :=
    mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
  have low : Summable (fun k => ‖a k‖*‖b (n-k)‖) :=
    .of_nonneg_of_le (fun _ => by positivity) bound ub
  apply (productMode_le a b n).trans
  apply (low.tsum_le_tsum bound ub).trans_eq
  rw [tsum_mul_left]
  exact congrArg (fun t => C*t) ((e.tsum_eq (fun i => ‖b i‖)).trans (abs_total b))

theorem square_summable (a : Spectrum h) : Summable (fun k => ‖a k‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((abs_summable a).mul_right ‖a‖)
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _)

theorem energy_product {a b : Spectrum h} {A B : ℝ} (ha : Energy a A) (hb : Energy b B) :
    Flat (product a b) ((A+B)/2) := by
  intro n
  let e : ℤ ≃ ℤ := Equiv.subLeft n
  have sb : Summable fun k => ‖b (n-k)‖^2 := e.summable_iff.mpr (square_summable b)
  have hs := ((square_summable a).add sb).div_const 2
  have bound (k : ℤ) : ‖a k‖*‖b (n-k)‖ ≤ (‖a k‖^2+‖b (n-k)‖^2)/2 := by
    nlinarith only [sq_nonneg (‖a k‖-‖b (n-k)‖)]
  have low : Summable (fun k => ‖a k‖*‖b (n-k)‖) :=
    .of_nonneg_of_le (fun _ => by positivity) bound hs
  apply (productMode_le a b n).trans
  apply (low.tsum_le_tsum bound hs).trans
  rw [tsum_div_const,(square_summable a).tsum_add sb]
  exact div_le_div_of_nonneg_right (add_le_add ha
    ((e.tsum_eq (fun i => ‖b i‖^2)).le.trans hb)) (by norm_num)

end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.harmonic_bound
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.energy_product
