import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth cutoff on the expanding interval and its spatial and temporal estimates. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

/-- The transition is strictly inside the prescribed overlap. -/
def χ (x : ℝ) : ℝ := Real.smoothTransition (7 - 10 * x)

theorem χ_smooth : ContDiff ℝ ∞ χ := by
  unfold χ
  fun_prop

theorem χ_nonneg (x : ℝ) : 0 ≤ χ x := Real.smoothTransition.nonneg _
theorem χ_le_one (x : ℝ) : χ x ≤ 1 := Real.smoothTransition.le_one _

theorem χ_near_one {x : ℝ} (hx : x ≤ 11/20) :
    χ =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [Iio_mem_nhds (show x < (3:ℝ)/5 by linarith)] with y hy
  apply Real.smoothTransition.one_of_one_le
  linarith [show y < 3/5 from hy]

theorem χ_near_zero {x : ℝ} (hx : 3/4 ≤ x) :
    χ =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [Ioi_mem_nhds (show (7:ℝ)/10 < x by linarith)] with y hy
  apply Real.smoothTransition.zero_of_nonpos
  linarith [show 7/10 < y from hy]

theorem χ_one {x : ℝ} (hx : x ≤ 11/20) : χ x = 1 := (χ_near_one hx).eq_of_nhds
theorem χ_zero {x : ℝ} (hx : 3/4 ≤ x) : χ x = 0 := (χ_near_zero hx).eq_of_nhds

theorem χ_out {x : ℝ} (hx : x ≤ 11/20 ∨ 3/4 ≤ x) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n χ x = 0 := by
  rcases hx with hx | hx
  · rw [(χ_near_one hx).iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn.ne']
  · rw [(χ_near_zero hx).iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn.ne']

private theorem finite_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, |iteratedDeriv n χ x| ≤ M := by
  have each (n : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv n χ x| ≤ C := by
    have c := (contDiff_infty.mp χ_smooth n).continuous_iteratedDeriv' n
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (11:ℝ)/20) (b := 3/4)).bddAbove_image
      c.abs.continuousOn
    refine ⟨max 1 C, fun x => ?_⟩
    by_cases h : n = 0
    · rw [h, iteratedDeriv_zero, abs_of_nonneg (χ_nonneg x)]
      exact (χ_le_one x).trans (le_max_left _ _)
    by_cases hx : x ∈ Icc (11/20) (3/4)
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    have hout : x ≤ 11/20 ∨ 3/4 ≤ x := by
      by_contra! H
      exact hx ⟨H.1.le, H.2.le⟩
    rw [χ_out hout (Nat.pos_of_ne_zero h), abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  choose C hC using each
  obtain ⟨M, hM⟩ := ((finite_Iic 4).image C).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun n hn x =>
    (hC n x).trans ((hM ⟨n, hn, rfl⟩).trans (le_max_right _ _))⟩

def bound : ℝ := finite_bound.choose

theorem bound_nonneg : 0 ≤ bound := finite_bound.choose_spec.1

theorem χ_bound (x : ℝ) {n : ℕ} (hn : n ≤ 4) :
    |iteratedDeriv n χ x| ≤ bound := finite_bound.choose_spec.2 n hn x

def cutoff (L x : ℝ) : ℝ := χ (x / L)

theorem cutoff_smooth (L : ℝ) : ContDiff ℝ ∞ (cutoff L) :=
  χ_smooth.comp (contDiff_id.div_const L)

theorem cutoff_nonneg (L x : ℝ) : 0 ≤ cutoff L x := χ_nonneg _
theorem cutoff_le_one (L x : ℝ) : cutoff L x ≤ 1 := χ_le_one _

theorem cutoff_deriv (L x : ℝ) (n : ℕ) :
    iteratedDeriv n (cutoff L) x = iteratedDeriv n χ (x / L) / L ^ n := by
  have he : cutoff L = fun y => χ (L⁻¹ * y) := by
    funext y
    rw [cutoff, div_eq_inv_mul]
  rw [he, iteratedDeriv_comp_const_mul (contDiff_infty.mp χ_smooth n) L⁻¹, inv_pow,
    div_eq_inv_mul, div_eq_inv_mul]

variable {L x : ℝ}

private theorem left_scaled (hL : 1 ≤ L) (hx : x ≤ 11*L/20) : x/L ≤ 11/20 := by
  apply (div_le_iff₀ (zero_lt_one.trans_le hL)).2
  linarith

private theorem right_scaled (hL : 1 ≤ L) (hx : 3*L/4 ≤ x) : 3/4 ≤ x/L := by
  apply (le_div_iff₀ (zero_lt_one.trans_le hL)).2
  linarith

theorem cutoff_one (hL : 1 ≤ L) (hx : x ≤ 11*L/20) : cutoff L x = 1 :=
  χ_one (left_scaled hL hx)

theorem cutoff_zero (hL : 1 ≤ L) (hx : 3*L/4 ≤ x) : cutoff L x = 0 :=
  χ_zero (right_scaled hL hx)

theorem cutoff_out (hL : 1 ≤ L) (hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (cutoff L) x = 0 := by
  rw [cutoff_deriv, χ_out (hx.imp (left_scaled hL) (right_scaled hL)) hn, zero_div]

theorem cutoff_bound (hL : 1 ≤ L) (x : ℝ) {n : ℕ} (hn : n ≤ 4) :
    |iteratedDeriv n (cutoff L) x| ≤ bound / L ^ n := by
  have h : 0 ≤ L ^ n := pow_nonneg (zero_le_one.trans hL) _
  rw [cutoff_deriv, abs_div, abs_of_nonneg h]
  exact div_le_div_of_nonneg_right (χ_bound _ hn) h

theorem cutoff_small (hL : 1 ≤ L) (x : ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 4) :
    |iteratedDeriv n (cutoff L) x| ≤ bound / L := by
  apply (cutoff_bound hL x hn').trans
  exact div_le_div_of_nonneg_left bound_nonneg (zero_lt_one.trans_le hL)
    (le_self_pow₀ hL hn.ne')

def rate (L w x : ℝ) : ℝ := -(w * x / L^2) * deriv χ (x / L)

theorem cutoff_time {L : ℝ → ℝ} {t w : ℝ} (hL : 1 ≤ L t) (hd : HasDerivAt L w t)
    (x : ℝ) : HasDerivAt (fun s => cutoff (L s) x) (rate (L t) w x) t := by
  have hd' := (hasDerivAt_const t x).div hd (zero_lt_one.trans_le hL).ne'
  have hc := (χ_smooth.differentiable (by simp) (x / L t)).hasDerivAt
  rw [show rate (L t) w x = deriv χ (x/L t) * ((0 * L t - x * w) / L t ^ 2) by
    unfold rate
    ring]
  exact hc.comp t hd'

theorem rate_out (hL : 1 ≤ L) (w : ℝ) (hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x) :
    rate L w x = 0 := by
  rw [rate, ← iteratedDeriv_one, χ_out (hx.imp (left_scaled hL) (right_scaled hL))
    (show 0 < 1 by decide), mul_zero]

theorem rate_bound (hL : 1 ≤ L) (w x : ℝ) : |rate L w x| ≤ |w| * bound / L := by
  have hp := zero_lt_one.trans_le hL
  by_cases hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x
  · rw [rate_out hL w hx, abs_zero]
    exact div_nonneg (mul_nonneg (abs_nonneg _) bound_nonneg) hp.le
  rcases not_or.mp hx with ⟨hl, hr⟩
  have h₁ : |x| ≤ L := by rw [abs_le]; constructor <;> linarith
  have h₂ : |deriv χ (x/L)| ≤ bound := by
    rw [← iteratedDeriv_one]
    exact χ_bound _ (by decide)
  rw [rate, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (pow_pos hp 2)]
  calc
    _ ≤ (|w| * L / L^2) * bound := by
      exact mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) (sq_nonneg _)) h₂
        (abs_nonneg _) (div_nonneg (mul_nonneg (abs_nonneg _) hp.le) (sq_nonneg _))
    _ = _ := by rw [sq, mul_div_mul_right _ _ hp.ne', div_mul_eq_mul_div]

#print axioms cutoff_smooth
#print axioms cutoff_out
#print axioms cutoff_bound
#print axioms cutoff_small
#print axioms cutoff_time
#print axioms rate_bound

end LengthGrowth.RotatingFront.Rows.Join
