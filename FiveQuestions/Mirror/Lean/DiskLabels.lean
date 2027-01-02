module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Integer labels for regular high-stress orbits. The integers
m and n belong to the support period, M and N to the plane curve. -/
public noncomputable section
namespace FiveQuestions.DiskLabels

theorem amplitude {r s b e d : ℝ} (hr : 0 < r)
    (hb : e*b ≤ d*r) (hs : r-s ≤ d*r+e*b) (ht : 4*d ≤ 1) :
    r/2 ≤ s := by
  linarith only [hb, hs, mul_le_mul_of_nonneg_right ht hr.le]

/-- Scaled equation for the angle of the complete plane curve. -/
theorem relation {M N m n q a F : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < q) (hM : M = q*m) (hN : 2*N = q*a)
    (ha : (m/n)^2*(a/n-1) = F) :
    2*N-q*n = (q*n)^3/M^2*F := by
  rw [hN,hM,← ha]
  field_simp

theorem integer_window {l k : ℕ} (h : |(l:ℝ)-(k:ℝ)| < 1) : l = k := by
  have hlo : (l:ℝ) < (↑(k+1) : ℝ) := by
    push_cast
    linarith only [(abs_lt.mp h).2]
  have hhi : (k:ℝ) < (↑(l+1) : ℝ) := by
    push_cast
    linarith only [(abs_lt.mp h).1]
  have ha : l < k+1 := by exact_mod_cast hlo
  have hb : k < l+1 := by exact_mod_cast hhi
  omega

theorem label_from_period {M N m n q : ℕ}
    (hM : M = q*m) (hN : 2*N = q*n)
    (hu : m.Coprime n) (hv : N.Coprime q) :
    M.Coprime N ∧ q = M.gcd 2 := by
  have ht : M.gcd (2*N) = q := by
    rw [hN,hM,Nat.gcd_mul_left,hu.gcd_eq_one,Nat.mul_one]
  have hf : M.gcd N ∣ q := by
    rw [← ht]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left M N)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right M N) 2)
  have hc : M.Coprime N := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    rw [← hv.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right M N) hf
  refine ⟨hc,?_⟩
  rw [← ht, Nat.mul_comm 2 N]
  exact hc.symm.gcd_mul_left_cancel_right 2

theorem labels_converse {M N : ℕ} (hM : 0 < M) (h : M.Coprime N) :
    let q := M.gcd 2
    let m := M / q
    let n := 2*N / q
    q*m = M ∧ q*n = 2*N ∧ m.Coprime n ∧ N.Coprime q := by
  intro q m n
  have hq : M.gcd (2*N) = q := by
    rw [Nat.mul_comm]
    exact h.symm.gcd_mul_left_cancel_right 2
  have hqm : q ∣ M := Nat.gcd_dvd_left M 2
  have hqn : q ∣ 2*N := dvd_mul_of_dvd_left (Nat.gcd_dvd_right M 2) N
  refine ⟨Nat.mul_div_cancel' hqm,Nat.mul_div_cancel' hqn,?_,
    (Nat.Coprime.of_dvd_left hqm h).symm⟩
  dsimp only [m,n]
  rw [← hq]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hM)

/-- This is the square of n times the small parameter of the
resonance coefficient estimate. -/
theorem cubic_scale {M N m n q P : ℝ} (hm : 0 < m) (hp : 0 < P)
    (hq : 0 < q) (hM : M = q*m) (hN : 2*N = q*n) :
    n^2*(n/(m*P)) = 8*N^3/(P*M*q^2) := by
  rw [hM,show 8*N^3 = (q*n)^3 by rw [← hN]; ring]
  field_simp

theorem separation {D T : ℝ} (h : D = 2-T) (hb : |D| < 1) (hne : D ≠ 0) :
    (D < 0 ∧ 2 < T) ∨ (0 < D ∧ -2 < T ∧ T < 2) := by
  rcases lt_or_gt_of_ne hne with h₀ | h₀
  · exact Or.inl ⟨h₀,by linarith⟩
  · exact Or.inr ⟨h₀,by linarith [(abs_lt.mp hb).2],by linarith⟩

#print axioms amplitude
#print axioms relation
#print axioms integer_window
#print axioms label_from_period
#print axioms labels_converse
#print axioms cubic_scale
#print axioms separation
end FiveQuestions.DiskLabels
