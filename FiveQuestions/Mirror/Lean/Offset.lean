module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Signed displacement j = q n - 2 N. The same integer controls
primitivity, the angular equation and the resonant Fourier modes. -/
public noncomputable section
namespace FiveQuestions.Offset

theorem divides_offset {d h N : ℕ} {j : ℤ} (hd : d ∣ N)
    (he : (h:ℤ) = 2*N+j) : d ∣ h ↔ d ∣ j.natAbs := by
  have k : (d:ℤ) ∣ 2*N := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) 2
  rw [← Int.natCast_dvd_natCast,he,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
  constructor
  · intro h
    simpa using dvd_sub h k
  · exact fun g => dvd_add k g

theorem exact_gcd {h N M : ℕ} {j : ℤ} (he : (h:ℤ) = 2*N+j) :
    N.gcd (M.gcd h) = (M.gcd N).gcd j.natAbs := by
  apply Nat.dvd_antisymm
  · have hN := Nat.gcd_dvd_left N (M.gcd h)
    have hg := Nat.gcd_dvd_right N (M.gcd h)
    exact Nat.dvd_gcd (Nat.dvd_gcd (hg.trans (Nat.gcd_dvd_left M h)) hN)
      ((divides_offset hN he).mp (hg.trans (Nat.gcd_dvd_right M h)))
  · have hg := Nat.gcd_dvd_left (M.gcd N) j.natAbs
    have hN := hg.trans (Nat.gcd_dvd_right M N)
    exact Nat.dvd_gcd hN (Nat.dvd_gcd (hg.trans (Nat.gcd_dvd_left M N))
      ((divides_offset hN he).mpr (Nat.gcd_dvd_right _ _)))

theorem primitive {h N M : ℕ} {j : ℤ} (he : (h:ℤ) = 2*N+j) :
    N.Coprime (M.gcd h) ↔ (M.gcd N).Coprime j.natAbs := by
  unfold Nat.Coprime
  rw [exact_gcd he]

theorem exact_angle {m n q N M j h : ℝ} (hp : 0 < q) (hn : 0 < n)
    (hm : M = q*m) (hh : h = q*n) (hj : h = 2*N+j) :
    (m/n)^2 * (2*N/(q*n)-1) = -j*M^2/h^3 := by
  have ht : j = q*n - 2*N := by linarith only [hh,hj]
  rw [hm, hh, ht]
  field_simp
  ring

theorem small_interval {j : ℤ} {H C : ℝ} (h : |(j:ℝ)| ≤ C*H) (hc : C*H < 1) :
    j = 0 := by
  have ht : |j| < (1:ℤ) := by exact_mod_cast h.trans_lt hc
  rw [abs_lt] at ht
  omega

theorem vanishing_multiple {k x : ℤ} (hk : 0 < k) (hx : |x| < k)
    (hd : k ∣ x) : x = 0 := by
  obtain ⟨a,rfl⟩ := hd
  by_cases ha : a = 0
  · simp [ha]
  · have h : 1 ≤ |a| := by
      have hh := abs_pos.mpr ha
      omega
    rw [abs_mul,abs_of_pos hk] at hx
    exact (hx.not_ge (le_mul_of_one_le_right hk.le h)).elim

/-- No nonzero frequency in the prescribed box survives on the torus. -/
theorem two_angles {a b h j N M : ℤ} (hM : 0 < M) (hN : 0 < N)
    (hj : j ≠ 0) (hh : h = 2*N+j) (hs : |a*j| < N)
    (hm : |a*h+b*N| < M) (hd : M ∣ a*h+b*N) : a = 0 ∧ b = 0 := by
  have hx := vanishing_multiple hM hm hd
  rw [hh] at hx
  have hd' : N ∣ a*j := ⟨-(2*a+b),by linarith only [hx]⟩
  have ha := (mul_eq_zero.mp (vanishing_multiple hN hs hd')).resolve_right hj
  rw [ha,zero_mul,zero_add] at hx
  exact ⟨ha,(mul_eq_zero.mp hx).resolve_right hN.ne'⟩

theorem ellipses {a b h N : ℤ} (hh : h = 2*N) :
    a*h+b*N = (2*a+b)*N := by rw [hh]; ring

theorem turn_scale {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    2*N/(M/(2*N))^2 = 8*N^3/M^2 := by
  field_simp
  ring

#print axioms divides_offset
#print axioms exact_gcd
#print axioms primitive
#print axioms exact_angle
#print axioms small_interval
#print axioms vanishing_multiple
#print axioms two_angles
#print axioms ellipses
#print axioms turn_scale
end FiveQuestions.Offset
