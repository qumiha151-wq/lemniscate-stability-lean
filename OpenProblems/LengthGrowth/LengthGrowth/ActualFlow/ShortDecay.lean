import LengthGrowth.ActualFlow.ShortConvergence
import LengthGrowth.ActualFlow.ShortAutonomous
import LengthGrowth.ActualFlow.ShortStationary
noncomputable section
open scoped ContDiff
open Set Real
namespace LengthGrowth.RotatingFront
open Matching Tail

namespace Matching.Front
variable {a : Profile} (h : Front a)
include h

theorem observed_decay {g : State → ℝ} (hg : ContDiff ℝ ∞ g)
    (hz : g (equilibrium a.w) = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv n (fun t => g (profileState a t)) s| ≤ C*exp (-(1/8)*s) :=
  autonomous_observe motion_smooth (equilibrium_fixed _) (state_deriv a) (by norm_num)
    h.decay_from_zero hg hz n

theorem curvature_jet (n : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → |iteratedDeriv (n+1) a.k s| ≤ C*exp (-(1/8)*s) := by
  rw [iteratedDeriv_succ',a.k_first]
  exact h.observed_decay (g := fun x => x 1) (by fun_prop) rfl n

/-- The order of differentiation changes only the prefactor, even if
the requested number of derivatives is arbitrarily large. -/
theorem exponential_jet (m : ℕ) : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
    |a.k s-1| + |a.G s+a.w| + ∑ j ∈ Finset.range m, |iteratedDeriv (j+1) a.k s| ≤
      C*exp (-(1/8)*s) := by
  induction m with
  | zero =>
    obtain ⟨C,hC⟩ := h.decay_from_zero
    refine ⟨C+C,fun s hs => ?_⟩
    rw [Finset.range_zero,Finset.sum_empty,add_zero,add_mul]
    have g := (coord _ 3).trans (hC s hs)
    change |a.G s - -a.w| ≤ _ at g
    rw [sub_neg_eq_add] at g
    exact add_le_add ((coord _ 0).trans (hC s hs)) g
  | succ m ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := h.curvature_jet m
    refine ⟨C+D,fun s hs => ?_⟩
    rw [Finset.sum_range_succ,←add_assoc,add_mul]
    exact add_le_add (hC s hs) (hD s hs)

theorem bounded_coefficient : ∃ K : ℝ, 0 ≤ K ∧
    ∀ s : ℝ, 0 ≤ s → |deriv (deriv a.k) s + (a.k s)^3| ≤ K := by
  let g : State → ℝ := fun x => x 2 + x 0^3/2 - 1
  have gz : g (equilibrium a.w) = 0 := by
    change (1:ℝ)/2 + 1^3/2-1 = 0
    norm_num
  obtain ⟨C,hC⟩ := h.observed_decay (g:=g) (by unfold g; fun_prop) gz 0
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 le_rfl)
  refine ⟨C+1,by positivity,fun s hs => ?_⟩
  have b := (hC s hs).trans (mul_le_of_le_one_right c
    (Real.exp_le_one_iff.mpr (by linarith)))
  rw [iteratedDeriv_zero] at b
  rw [a.k_second]
  change |a.F s + a.k s ^ 3 / 2 - 1| ≤ _ at b
  rw [show a.F s-a.k s^3/2+a.k s^3 = a.F s+a.k s^3/2-1+1 by ring]
  exact (abs_add_le _ _).trans (add_le_add b (by norm_num))

end Matching.Front

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Matching.Front.exponential_jet
