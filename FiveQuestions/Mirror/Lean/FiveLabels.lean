module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Arithmetic for the number of primitive images with prescribed
turning number and number of inflections. -/
public noncomputable section
namespace FiveQuestions.FiveLabels

/-- Each admissible fraction has small squared-denominator error.
This version needs no comparison of the two denominators. -/
theorem fraction_error {s x m K C : ℝ} (hm : 0 < m)
    (hC : 0 < C) (hK : 0 ≤ K)
    (h : |s-x| ≤ K*x^3) (hsize : C*x^3*m^2 ≤ 1) :
    |s-x| * m^2 ≤ K/C := by
  apply (le_div_iff₀ hC).mpr
  calc
    _ ≤ (K*x^3)*m^2*C := by gcongr
    _ = K*(C*x^3*m^2) := by ring
    _ ≤ K*1 := mul_le_mul_of_nonneg_left hsize hK
    _ = K := mul_one K

/-- Divisor separation with the two bounds derived from the common slope. -/
theorem separation_bound {s x y d e K C : ℝ}
    (hs : 0 < s) (hd : 0 < d) (he : 0 < e)
    (hK : 0 < K) (hc : 128*K < C)
    (hx : |s-x| ≤ 8*K*s^3) (hy : |s-y| ≤ 8*K*s^3)
    (hd' : C*s^3*d^2 ≤ 8) (he' : C*s^3*e^2 ≤ 8) :
    |x-y| * d*e < 1 := by
  have h : 0 < C := by linarith
  have hp : C*s^3*d*e ≤ 8 := by
    nlinarith only [hd',he',mul_nonneg (show 0 ≤ C*s^3 by positivity) (sq_nonneg (d-e))]
  have hxy : |x-y| ≤ 16*K*s^3 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_le.mp hy).1,(abs_le.mp hy).2]
  apply (mul_lt_mul_iff_right₀ h).mp
  calc
    _ ≤ C*(16*K*s^3*d*e) := by gcongr
    _ = (16*K)*(C*s^3*d*e) := by ring
    _ ≤ (16*K)*8 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ < C*1 := by linarith

theorem fraction_eq {i j d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : |(i : ℝ)/d - (j : ℝ)/e| * d*e < 1) :
    i*e = j*d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hh : |(↑(i*e):ℝ) - ↑(j*d)| < 1 := by
    convert h using 1
    push_cast
    rw [show |(i:ℝ)/d - (j:ℝ)/e| * d*e = |((i:ℝ)/d - (j:ℝ)/e)*d*e| by
      rw [abs_mul,abs_mul,abs_of_pos hd',abs_of_pos he']]
    congr 1
    field_simp
  have hl : (↑(i*e):ℝ) < ↑(j*d+1) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(abs_lt.mp hh).2]
  have hr : (↑(j*d):ℝ) < ↑(i*e+1) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(abs_lt.mp hh).1]
  have ha : i*e < j*d+1 := by exact_mod_cast hl
  have hb : j*d < i*e+1 := by exact_mod_cast hr
  omega

theorem reduced_unique {i j d e : ℕ} (hd : 0 < d)
    (hi : i.Coprime d) (hj : j.Coprime e) (h : i*e = j*d) :
    d = e ∧ i = j := by
  have hl : d ∣ e := hi.symm.dvd_mul_left.mp (h.symm ▸ dvd_mul_left d j)
  have hr : e ∣ d := hj.symm.dvd_mul_left.mp (h ▸ dvd_mul_left e i)
  have he : d = e := Nat.dvd_antisymm hl hr
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hd h⟩

theorem first_shift {N q n : ℕ}
    (hlo : 0 < (↑(q*n):ℝ) - ↑(2*N))
    (hhi : (↑(q*n):ℝ) - ↑(2*N) < 2) :
    q*n = 2*N+1 := by
  have ha : 2*N < q*n := by exact_mod_cast sub_pos.mp hlo
  have hh : (↑(q*n):ℝ) < ↑(2*N+2) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith
  have hb : q*n < 2*N+2 := by exact_mod_cast hh
  omega

theorem recover_label {m n q v w k : ℕ}
    (hq : 0 < q) (hu : m.Coprime n) (hr : v.Coprime w)
    (hM : q*m = k*v) (hL : q*n = k*w) :
    k = q ∧ v = m ∧ w = n := by
  have h : (q*m).gcd (q*n) = q := by
    rw [Nat.gcd_mul_left,hu.gcd_eq_one,Nat.mul_one]
  rw [hM,hL,Nat.gcd_mul_left,hr.gcd_eq_one,Nat.mul_one] at h
  subst k
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hq hM.symm,Nat.eq_of_mul_eq_mul_left hq hL.symm⟩

theorem numerator_coprime {q n N : ℕ} (h : q*n = 2*N+1) :
    q.Coprime N := by
  have ht : (q*n).Coprime N := by
    rw [h,Nat.coprime_mul_right_add_left]
    simp
  exact (Nat.coprime_mul_iff_left.mp ht).1

theorem short_switch {a q n N : ℕ} (ha : 0 < a) (h : q*n = 2*N+1) :
    (2^a*q).Coprime N ↔ q*n % 4 = 3 := by
  rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff ha, Nat.coprime_two_left,
    and_iff_left (numerator_coprime h)]
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    omega
  · intro h₁
    exact ⟨N/2, by omega⟩

theorem window_signs {D B K : ℝ} (hb : 0 < B) (hk : 0 < K)
    (h : B < D) (hd : D < 2*B) :
    -(K*(D+B)^2)/(4*B) < -K*D ∧ -K*D < -(K*(D+B)^2)/(4*B)/2 := by
  have hz : 0 < 4*B := by positivity
  constructor
  · apply (div_lt_iff₀ hz).mpr
    nlinarith only [mul_pos hk (sq_pos_of_pos (sub_pos.mpr h))]
  · apply (lt_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    apply (lt_div_iff₀ hz).mpr
    nlinarith only [mul_pos hk (mul_pos (sub_pos.mpr hd) (sub_pos.mpr h)),
      mul_pos hk (mul_pos hb (sub_pos.mpr h)),mul_pos hk (sq_pos_of_pos hb)]

#print axioms fraction_error
#print axioms separation_bound
#print axioms fraction_eq
#print axioms reduced_unique
#print axioms first_shift
#print axioms recover_label
#print axioms numerator_coprime
#print axioms short_switch
#print axioms window_signs
end FiveQuestions.FiveLabels
