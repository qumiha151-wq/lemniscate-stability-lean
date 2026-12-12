import LengthGrowth.ActualFlow.ShortRowBridge
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short.Signed
open Tail Matching RealPlanes

/-- The coefficient at zero stays unchanged. Padding to a common degree
adds zero to both sums, even when the actual degree is smaller. -/
def lo (n : ℕ) (p : Polynomial ℤ) : ℤ :=
  p.coeff 0 + ∑ i ∈ Finset.range n, min (p.coeff (i+1)) 0

def hi (n : ℕ) (p : Polynomial ℤ) : ℤ :=
  p.coeff 0 + ∑ i ∈ Finset.range n, max (p.coeff (i+1)) 0

def magp (n : ℕ) (p : Polynomial ℤ) (b : ℤ) : ℤ :=
  max |lo n p-b| |hi n p-b|

def floorp (n : ℕ) (p : Polynomial ℤ) : ℤ :=
  max 0 (max (lo n p) (-hi n p))

def value (p : Polynomial ℤ) (t : ℝ) : ℝ :=
  p.eval₂ (Int.castRingHom ℝ) t

private theorem term (a : ℤ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ((min a 0 : ℤ) : ℝ) ≤ (a:ℝ)*x^n ∧ (a:ℝ)*x^n ≤ ((max a 0 : ℤ) : ℝ) := by
  have h0 := pow_nonneg hx.1 n
  have h1 := pow_le_one₀ hx.1 hx.2 (n := n)
  rcases le_total a 0 with h|h
  · rw [min_eq_left h,max_eq_right h,Int.cast_zero]
    have a0 : (a:ℝ) ≤ 0 := by exact_mod_cast h
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left h1 a0],
      mul_nonpos_of_nonpos_of_nonneg a0 h0⟩
  · rw [min_eq_right h,max_eq_left h,Int.cast_zero]
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h
    exact ⟨mul_nonneg a0 h0,mul_le_of_le_one_right a0 h1⟩

theorem interval {n : ℕ} {p : Polynomial ℤ} (degree : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    value p t ∈ Icc (lo n p : ℝ) (hi n p : ℝ) := by
  unfold value lo hi
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le degree),
    Finset.sum_range_succ']
  simp only [Int.coe_castRingHom, pow_zero, mul_one, Int.cast_add, Int.cast_sum]
  rw [add_comm _ ((p.coeff 0 : ℤ) : ℝ)]
  exact ⟨add_le_add_right (Finset.sum_le_sum fun i _ => (term _ ht (i+1)).1) _,
    add_le_add_right (Finset.sum_le_sum fun i _ => (term _ ht (i+1)).2) _⟩

theorem scaled {n : ℕ} {p : Polynomial ℤ} (degree : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) :
    value p t / q ∈ Icc ((lo n p : ℝ)/q) ((hi n p : ℝ)/q) :=
  ⟨div_le_div_of_nonneg_right (interval degree ht).1 hq.le,
    div_le_div_of_nonneg_right (interval degree ht).2 hq.le⟩

theorem upper {n : ℕ} {p : Polynomial ℤ} (degree : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) (b : ℤ) :
    |value p t / q - (b:ℝ)/q| ≤ (magp n p b : ℝ)/q := by
  rw [← sub_div,abs_div,abs_of_pos hq]
  apply div_le_div_of_nonneg_right _ hq.le
  have h := interval degree ht
  have a : value p t-(b:ℝ) ∈ Icc ((lo n p:ℝ)-(b:ℝ)) ((hi n p:ℝ)-(b:ℝ)) :=
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  simpa [magp,maxMag] using le_maxMag a

theorem unshifted {n : ℕ} {p : Polynomial ℤ} (degree : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) :
    |value p t / q| ≤ (magp n p 0 : ℝ)/q := by
  simpa only [Int.cast_zero,zero_div,sub_zero] using upper degree ht hq 0

theorem lower {n : ℕ} {p : Polynomial ℤ} (degree : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {q : ℝ} (hq : 0 < q) :
    (floorp n p:ℝ)/q ≤ |value p t / q| := by
  rw [abs_div,abs_of_pos hq]
  apply div_le_div_of_nonneg_right _ hq.le
  simpa [floorp,minMag] using minMag_le (interval degree ht)

theorem floorp_nonneg (n : ℕ) (p : Polynomial ℤ) : 0 ≤ floorp n p := le_max_left _ _

end LengthGrowth.RotatingFront.Short.Signed
#print axioms LengthGrowth.RotatingFront.Short.Signed.interval
#print axioms LengthGrowth.RotatingFront.Short.Signed.upper
