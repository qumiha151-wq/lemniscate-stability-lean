module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Backward turning estimate on arbitrarily sparse time slabs.
    A is the squared norm of the primitive comparing the signed angular
    density to a nonnegative terminal solution. -/
public noncomputable section

open MeasureTheory Set
namespace FiveQuestions.Turning

theorem tangent {r b d q : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : b ≤ d*r) : b*(2*q-r) ≤ q^2*d := by
  apply le_of_mul_le_mul_right _ hr
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg q),
    mul_nonneg hb (sq_nonneg (q-r))]

/-- Integration uses the upper bound for the fourth moment, without
    a pointwise upper bound on it. The constant B can depend on the
    initial comparison time, independently of the terminal data. -/
theorem slab {A D R : ℝ → ℝ} {T B C : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc T (2*T), HasDerivAt A (D t) t)
    (hi : IntervalIntegrable D volume T (2*T))
    (hj : IntervalIntegrable R volume T (2*T))
    (hp : ∀ t ∈ Icc T (2*T), 0 < R t ∧ B ≤ D t*R t)
    (hmean : (∫ t in T..2*T, R t) ≤ C*T^2) :
    A T + B/C ≤ A (2*T) := by
  have ht : T ≤ 2*T := by linarith
  have hx : IntervalIntegrable (fun _ : ℝ => 2*(C*T)) volume T (2*T) :=
    intervalIntegrable_const
  have hc := intervalIntegral.integral_mono_on ht ((hx.sub hj).const_mul B)
    (hi.const_mul ((C*T)^2)) (fun t h => tangent (hp t h).1 hB (hp t h).2)
  have hd' : ∀ t ∈ uIcc T (2*T), HasDerivAt A (D t) t := by
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hx hj,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (C*T)^2 by positivity)
  have he : (C*T)^2 * (B/C) = B*(C*T^2) := by field_simp
  rw [mul_add,he]
  linarith only [hc, mul_le_mul_of_nonneg_left hmean hB]

/-- Arbitrarily long bounded terminal comparisons force zero initial
    discrepancy. No common terminal solution for different n is assumed. -/
theorem no_reversal {x k H : ℝ} (hx : 0 ≤ x) (hk : 0 < k)
    (h : ∀ n : ℕ, ∃ Y : ℕ → ℝ, 0 ≤ Y 0 ∧ Y n ≤ H ∧
         ∀ i < n, Y i + k*x ≤ Y (i+1)) : x = 0 := by
  by_contra hn
  have hpos := mul_pos hk (lt_of_le_of_ne hx (Ne.symm hn))
  obtain ⟨n,hn⟩ := exists_nat_gt (H / (k*x))
  obtain ⟨Y,hy,hb,hy'⟩ := h n
  have hs (i : ℕ) (hi : i ≤ n) : (i : ℝ) * (k*x) ≤ Y i := by
    induction i with
    | zero => simpa using hy
    | succ j ih =>
      have hstep := hy' j hi
      push_cast
      linarith only [hstep, ih (Nat.le_of_succ_le hi)]
  exact ((div_lt_iff₀ hpos).mp hn).not_ge ((hs n le_rfl).trans hb)

/-- Cancellation for the angle-coordinate evolution. -/
theorem density {f v p q : ℝ} (hv : 0 < v) :
    (f^2/v^3) * p - (f^3/v^4) * (q + f^2/v^3) =
      (f^2/v^3)*p - (f^3/v^4)*q - f^5/v^7 := by
  field_simp
  ring

#print axioms tangent
#print axioms slab
#print axioms no_reversal
#print axioms density
end FiveQuestions.Turning
