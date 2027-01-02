module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Multiplicity in a thin angular interval. In particular there is a
single primitive pair M,N with M divisible by all prescribed moduli
and M/(2N) arbitrarily close to a prescribed positive real. -/
public noncomputable section
namespace FiveQuestions.Multiplicity

theorem joint_coprime (D J : ℕ) : Nat.Coprime (D*D) (D*J+1) := by
  have h : Nat.Coprime (D*J+1) D := by rw [Nat.coprime_mul_left_add_left]; simp
  exact Nat.coprime_mul_iff_left.mpr ⟨h.symm,h.symm⟩

theorem rounding_error {x e L D J : ℝ} (hx : 0 < x) (he : 0 < e)
    (hL : 0 < L) (hD : 1 ≤ D) (hJ : 0 ≤ J)
    (hlo : 2*x*J ≤ D) (hhi : D ≤ 2*x*J+L) (hlarge : L+2*x < 2*e*J) :
    |D*D / (2*(D*J+1))-x| < e := by
  have hd : 0 < D := by linarith only [hD]
  have hpos : 0 < 2*(D*J+1) := by positivity
  have ha := mul_lt_mul_of_pos_left hlarge hd
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
    linarith only [ha, mul_le_mul_of_nonneg_left hlo hd.le, he,
      mul_pos hL hd,mul_le_mul_of_nonneg_left hD hx.le]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hpos]
    linarith only [ha, mul_le_mul_of_nonneg_left hhi hd.le, he, hx, mul_pos hx hd]

theorem all_moduli {L : ℕ} (hL : 0 < L) {x e : ℝ} (hx : 0 < x) (he : 0 < e) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ M.Coprime N ∧
      (∀ m : ℕ, m ∣ L → m ∣ M) ∧ |(M:ℝ)/(2*N)-x| < e := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (((L:ℝ)+2*x)/(2*e))
  have hbig := (div_lt_iff₀ (show 0 < 2*e by positivity)).mp hJ
  let a := 2*x*J/L
  let k := ⌊a⌋₊+1
  let D := L*k
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hk : 0 < k := Nat.succ_pos _
  have hd : 0 < D := Nat.mul_pos hL hk
  have hde : (D:ℝ) = (L:ℝ)*(⌊a⌋₊ + (1:ℝ)) := by
    dsimp [D,k]
    push_cast
    rfl
  have ht : (L:ℝ)*a = 2*x*J := by
    dsimp [a]
    field_simp
  have ht' : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨D*D, D*J+1, Nat.mul_pos hd hd, Nat.succ_pos _, joint_coprime D J, ?_, ?_⟩
  · intro m hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm k) D
  · push_cast
    apply rounding_error hx he hl (by exact_mod_cast hd) (Nat.cast_nonneg J)
    · rw [hde, ← ht]
      exact (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) hl).le
    · rw [hde, ← ht,mul_add,mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.floor_le ht') hl.le) _
    · linarith only [hbig]

theorem two_progressions (p n : ℕ) (hn : 0 < p*n) :
    (p*n+1).Coprime n ∧ (p*n-1).Coprime n := by
  constructor
  · rw [Nat.coprime_mul_right_add_left]; simp
  · have h : (p*n).Coprime (p*n-1) := (Nat.coprime_self_sub_right hn).mpr (by simp)
    exact (Nat.coprime_mul_iff_left.mp h).2.symm

theorem angular_drift {T n m : ℝ} (ht : 0 < T) (hn : 0 < n) :
    let y := T*(m/n-T)
    (m/n)^2*(m/(n*T)-1) = y*(1+y/T^2)^2 := by
  intro y
  dsimp [y]
  field_simp
  ring

theorem scaled_separation {h k m n T : ℝ} (hh : 0 < h) (hn : 0 < n) (ht : 0 < T)
    (hsep : 1 ≤ |k*n-m*h|) : T/(h*n) ≤ |T*(k/h-T)-T*(m/n-T)| := by
  rw [show T*(k/h-T)-T*(m/n-T) = T/(h*n)*(k*n-m*h) by field_simp; ring,
    abs_mul, abs_of_pos (show 0 < T/(h*n) by positivity)]
  exact le_mul_of_one_le_right (by positivity) hsep

theorem boundary_gain {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/10) :
    8*x < 2/(1+x)^2 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  have hu : (1+x)^2 ≤ (11/10:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hu hx, hs]

#print axioms joint_coprime
#print axioms rounding_error
#print axioms all_moduli
#print axioms two_progressions
#print axioms angular_drift
#print axioms scaled_separation
#print axioms boundary_gain
end FiveQuestions.Multiplicity
