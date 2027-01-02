module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Uniform inverse for any cycle and for bi-infinite orbits. -/
public noncomputable section
open Filter Topology
namespace FiveQuestions.PulseShift

variable {ι : Type*} {χ C : ℝ}

theorem small_inverse (p : ι → ι) (g : ι → ℝ)
    (h : |χ| < 1) (hg : ∀ x, |g x| ≤ C) :
    ∃ v : ι → ℝ, (∀ x, v x - χ * v (p x) = g x) ∧
        ∀ x, |v x| ≤ C/(1 - |χ|) := by
  let f (x : ι) (n : ℕ) := χ^n * g (p^[n] x)
  have ht := (summable_geometric_of_lt_one (abs_nonneg χ) h).mul_right C
  have hb (x : ι) (n : ℕ) : ‖f x n‖ ≤ |χ|^n*C := by
    dsimp [f]
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hg _) (by positivity)
  have hs (x : ι) : Summable (f x) := Summable.of_norm_bounded ht (hb x)
  refine ⟨fun x => ∑' n, f x n, ?_, ?_⟩
  · intro x
    change (∑' n, f x n) - χ * (∑' n, f (p x) n) = g x
    have hp (n : ℕ) : f x (n+1) = χ * f (p x) n := by
      simp only [f, pow_succ, Function.iterate_succ_apply]
      ring
    rw [(hs x).tsum_eq_zero_add, ← tsum_mul_left,
        tsum_congr hp, add_sub_cancel_right]
    simp [f]
  · intro x
    rw [← Real.norm_eq_abs]
    have hn : Summable (fun i => ‖f x i‖) := Summable.of_norm_bounded ht (by
      intro i
      rw [norm_norm]
      exact hb x i)
    refine le_trans (norm_tsum_le_tsum_norm hn) ?_
    refine le_trans (hn.tsum_le_tsum (hb x) ht) ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg χ) h]
    exact le_of_eq (by rw [div_eq_mul_inv, mul_comm])

theorem small_kernel (p : ι → ι) {v : ι → ℝ}
    (h : |χ| < 1) (hv : ∀ x, |v x| ≤ C)
    (he : ∀ x, v x = χ*v (p x)) : ∀ x, v x = 0 := by
  have hi (n : ℕ) (x : ι) : |v x| ≤ |χ|^n*C := by
    induction n generalizing x with
    | zero => simpa using hv x
    | succ n ih =>
      rw [he x, abs_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (p x)) (abs_nonneg _)
  intro x
  have ht : Tendsto (fun n : ℕ => |χ|^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg χ) h).mul_const C
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => hi n x))

theorem inverse (p : Equiv.Perm ι) (g : ι → ℝ)
    (h : |χ| ≠ 1) (hg : ∀ x, |g x| ≤ C) :
    ∃ v : ι → ℝ, (∀ x, v x - χ * v (p x) = g x) ∧
        ∀ x, |v x| ≤ C / |1 - (|χ|)| := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact small_inverse p g h hg
  have ha : 0 < |χ| := by linarith
  have hn : χ ≠ 0 := abs_pos.mp ha
  have hk : |χ⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
  obtain ⟨v,he,hv⟩ := small_inverse p.symm (fun x => - g (p.symm x) / χ)
    hk (C := C/|χ|) (by
      intro x
      rw [abs_div,abs_neg]
      exact div_le_div_of_nonneg_right (hg _) ha.le)
  refine ⟨v,?_,?_⟩
  · intro x
    have ht := he (p x)
    rw [p.symm_apply_apply] at ht
    field_simp at ht
    linarith
  · intro x
    refine le_trans (hv x) (le_of_eq ?_)
    rw [abs_inv, abs_of_neg (sub_neg.mpr h)]
    have hp : |χ|-1 ≠ 0 := by linarith
    field_simp
    ring

theorem solve_kernel (p : Equiv.Perm ι) {v : ι → ℝ}
    (h : |χ| ≠ 1) (hv : ∀ x, |v x| ≤ C)
    (he : ∀ x, v x = χ*v (p x)) : ∀ x, v x = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact small_kernel p h hv he
  have ha : 0 < |χ| := by linarith
  have hn : χ ≠ 0 := abs_pos.mp ha
  have hk : |χ⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
  apply small_kernel p.symm hk hv
  intro x
  rw [he (p.symm x), p.apply_symm_apply, inv_mul_cancel_left₀ hn]

/-- Exact elimination of the two other variations in an AAB block. -/
theorem eliminate {a b c d x u v w g k l : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h₁ : b*w-x=g) (h₂ : x-a*u=k) (h₃ : c*u-d*v=l) :
    v - (c*b/(a*d))*w = -(c*(g+k)+a*l)/(a*d) := by
  rw [← h₁, ← h₂, ← h₃]
  field_simp
  ring

theorem two_gaps {a b c d : ℝ} (h : a*d ≠ c*b)
    (ha : a ≠ 0) (hd : d ≠ 0) : c*b/(a*d) ≠ 1 := by
  exact fun e => h ((div_eq_one_iff_eq (mul_ne_zero ha hd)).mp e).symm

#print axioms small_inverse
#print axioms small_kernel
#print axioms inverse
#print axioms solve_kernel
#print axioms eliminate
#print axioms two_gaps
end FiveQuestions.PulseShift
