import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The coefficient of the neutral equation, the distribution of
    homoclinic visits and uniform control of the angular error. -/
noncomputable section
namespace FiveQuestions.Axis

theorem simple_pole {s a M d r W : ℝ} (ht : a*s = W-M*d)
    (hc : s+M*r = 0) : W = M*(d-a*r) := by
  linear_combination a * hc - ht

theorem exceptional_count {M N c W : ℝ} (hw : W ≠ 0)
    (hM : W = M*c) (hN : W = N*c) : M = N := by
  have hc : c ≠ 0 := by
    intro he
    apply hw
    rw [hM, he, mul_zero]
  exact mul_right_cancel₀ hc (hM.symm.trans hN)

theorem net_angle {b h q t u d E : ℝ}
    (hh : h ≠ 0) (he : h^2*u = q*t)
    (hd : |d - b*u| ≤ E) :
    |d - b*q*t/h^2| ≤ E := by
  have hi : b*q*t/h^2 = b*u := by
    apply (div_eq_iff (pow_ne_zero _ hh)).mpr
    linear_combination -b * he
  rwa [hi]

def F (g : ℝ → ℝ) (W D v : ℝ) := v + (g v - W*v)/D

theorem ends {g : ℝ → ℝ} {W D : ℝ} (h₀ : g 0 = 0) (h₁ : g 1 = W) :
    F g W D 0 = 0 ∧ F g W D 1 = 1 := by
  simp [F, h₀, h₁]

theorem reflect {g : ℝ → ℝ} {D x : ℝ} (hs : g (1-x) = -g x) :
    F g 0 D (1-x) = 1 - F g 0 D x := by
  unfold F
  rw [hs]
  ring

theorem spacing {g : ℝ → ℝ} {W D x y : ℝ} (hd : D ≠ 0)
    (h : 2 * |(g y-g x)-W*(y-x)| ≤ |D| * (y-x)) :
    (y-x)/2 ≤ F g W D y - F g W D x ∧
    F g W D y - F g W D x ≤ 3*(y-x)/2 := by
  have he : F g W D y - F g W D x =
      y-x + ((g y-g x)-W*(y-x))/D := by
    unfold F
    ring
  have hb : |((g y-g x)-W*(y-x))/D| ≤ (y-x)/2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hd)]
    linarith only [h]
  rw [he]
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor <;> linarith only [hl, hu]

/-- At most one adjacent mark needs to be inspected on either side.
    i starts at zero.  N is the number passed. -/
theorem prefix_error {M N : ℕ} {u : ℕ → ℝ} {t : ℝ}
    (hle : N ≤ M) (ht : 0 ≤ t) (hu : t ≤ M)
    (hquant : ∀ i < M, |u i - (i:ℝ) - 1/2| ≤ 1/4)
    (past : ∀ i < N, u i ≤ t)
    (future : ∀ i < M, N ≤ i → t ≤ u i) :
    |(N:ℝ)-t| ≤ 3/4 := by
  rw [abs_le]
  constructor
  · rcases hle.eq_or_lt with h|h
    · subst N
      linarith
    · obtain ⟨_,hx⟩ := abs_le.mp (hquant N h)
      linarith [future N h le_rfl]
  · cases N with
    | zero => simp only [Nat.cast_zero]; linarith
    | succ n =>
      have hn := Nat.lt_succ_self n
      obtain ⟨hx,_⟩ := abs_le.mp (hquant n (hn.trans_le hle))
      rw [Nat.cast_succ]
      linarith [past n hn]

theorem follow {g : ℝ → ℝ} {W D d x N M : ℝ}
    (hd : D ≠ 0) (hD : D = M*d)
    (he : |N-M * F g W D x| ≤ 2) :
    |(W-D)*x+d*N-g x| ≤ 2*|d| := by
  have hi : (W-D)*x+d*N-g x = d*(N-M * F g W D x) := by
    unfold F
    field_simp
    rw [hD]
    ring
  rw [hi, abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

open Finset
theorem part_visit {ι : Type} (s t : Finset ι) (a : ι → ℝ)
    (ht : t ⊆ s) {V : ℝ} (hv : ∑ i ∈ s, |a i| ≤ V) :
    |∑ i ∈ t, a i| ≤ V ∧
    |(∑ i ∈ t, a i) - ∑ i ∈ s, a i| ≤ V := by
  classical
  have sub : ∀ u : Finset ι, u ⊆ s → |∑ i ∈ u, a i| ≤ V := by
    intro u hu
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum_of_subset_of_nonneg hu fun i _ _ => abs_nonneg (a i)).trans hv)
  refine ⟨sub t ht, ?_⟩
  rw [abs_sub_comm, ← sum_sdiff_eq_sub ht]
  exact sub _ sdiff_subset

theorem arclength_fraction {r u k n K E : ℝ}
    (hn : 0 < n) (hk : 0 ≤ k) (hkn : k ≤ n) (hr : 0 < r) (he : 0 ≤ E)
    (h₁ : |u - k*K| ≤ k*E) (h₂ : |r - n*K| ≤ n*E) :
    |u/r - k/n| ≤ 2*n*E/r := by
  have hv := mul_le_mul_of_nonneg_left h₂ hk
  have hkv : |k*(r-n*K)| ≤ k*(n*E) := by
    rw [abs_mul, abs_of_nonneg hk]
    exact hv
  have hnu : |n*(u-k*K)| ≤ n*(k*E) := by
    rw [abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left h₁ hn.le
  have hp := mul_le_mul_of_nonneg_left hkn (mul_nonneg hn.le he)
  rw [div_sub_div _ _ hr.ne' hn.ne', abs_div, abs_of_pos (mul_pos hr hn)]
  apply (div_le_iff₀ (mul_pos hr hn)).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hr.ne']
  obtain ⟨hxl,hxu⟩ := abs_le.mp hnu
  obtain ⟨hyl,hyu⟩ := abs_le.mp hkv
  rw [abs_le]
  constructor <;> linarith only [hxl,hxu,hyl,hyu,hp]

#print axioms simple_pole
#print axioms exceptional_count
#print axioms net_angle
#print axioms ends
#print axioms reflect
#print axioms spacing
#print axioms prefix_error
#print axioms follow
#print axioms part_visit
#print axioms arclength_fraction
end FiveQuestions.Axis
