import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A normalized smooth cutoff for the quarter-arc closure correction. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Corrector

private theorem uniform_derivatives {ζ : ℝ → ℝ} (h : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, n ≤ k → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M := by
  have bound (n : ℕ) : ∃ C : ℝ, ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ C := by
    have c := (contDiff_infty.mp h n).continuous_iteratedFDeriv (m := n) le_rfl
    have r := (hc.iteratedFDeriv n).isCompact_range c
    obtain ⟨C, hC⟩ := r.bddAbove_image continuous_norm.continuousOn
    refine ⟨C, fun y => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC ⟨_, ⟨y, rfl⟩, rfl⟩
  choose C hC using bound
  obtain ⟨M, hM⟩ := ((finite_Iic k).image C).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun n hn y =>
    (hC n y).trans ((hM ⟨n, hn, rfl⟩).trans (le_max_right _ _))⟩

theorem exists_cutoff :
    ∃ (ζ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ ζ ∧ 0 ≤ M ∧
      Function.support ζ ⊆ Ioo (1/4) (1/2) ∧ (∫ y in (0:ℝ)..1, ζ y) = 1 ∧
      ∀ n : ℕ, n ≤ 6 → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M := by
  let b : ContDiffBump (3/8 : ℝ) := ⟨1/32, 1/16, by norm_num, by norm_num⟩
  let ζ := b.normed volume
  have h : ContDiff ℝ ∞ ζ := b.contDiff_normed
  have hc : HasCompactSupport ζ := b.hasCompactSupport_normed
  obtain ⟨M, hM, hd⟩ := uniform_derivatives h hc 6
  have sub : Function.support ζ ⊆ Ioo (1/4) (1/2) := by
    unfold ζ
    rw [b.support_normed_eq]
    intro y hy
    change dist y (3/8 : ℝ) < 1/16 at hy
    rw [Real.dist_eq, abs_lt] at hy
    constructor <;> linarith
  refine ⟨ζ, M, h, hM, sub, ?_, hd⟩
  have sub' : Function.support ζ ⊆ Ioc 0 1 := by
    intro y hy
    obtain ⟨hl, hu⟩ := sub hy
    constructor <;> linarith
  rw [intervalIntegral.integral_eq_integral_of_support_subset sub']
  exact b.integral_normed

#print axioms exists_cutoff

end LengthGrowth.RotatingFront.Corrector
