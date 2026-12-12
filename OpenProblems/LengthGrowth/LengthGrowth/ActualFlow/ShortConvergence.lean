import LengthGrowth.ActualFlow.ShortSmooth
import LengthGrowth.ActualFlow.ShortNonlinear
noncomputable section
open scoped ContDiff
open Set Real
namespace LengthGrowth.RotatingFront
open Matching Tail

namespace Matching

def equilibrium (w : ℝ) : State := ![1,0,1/2,-w,w]

theorem equilibrium_fixed (w : ℝ) : motion (equilibrium w) = 0 := by
  funext i
  fin_cases i <;> simp [motion,equilibrium]

theorem motion_smooth : ContDiff ℝ ∞ motion := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [motion] <;> fun_prop

theorem state_deriv (a : Profile) (s : ℝ) :
    HasDerivAt (profileState a) (motion (profileState a s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact a.dk s
  · exact a.dp s
  · exact a.dF s
  · exact a.dG s
  · exact hasDerivAt_const s a.w

theorem state_error (a : Profile) (s : ℝ) :
    ‖profileState a s - equilibrium a.w‖ ≤ ‖readout (profileState a s)‖ := by
  have e : Short.head4 (profileState a s - equilibrium a.w) = readout (profileState a s) := by
    apply eq4
    · rfl
    · exact sub_zero (a.p s)
    · rfl
    · exact sub_neg_eq_add (a.G s) a.w
  rw [←e]
  exact Short.head4_bound _ (sub_self a.w)

/-- Moving the start of the estimate to zero costs only a constant.
All five entries are controlled at the same rate. -/
theorem Front.decay_from_zero {a : Profile} (h : Front a) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖profileState a s - equilibrium a.w‖ ≤ C * exp (-(1/8)*s) := by
  have cy : Continuous (profileState a) :=
    continuous_iff_continuousAt.mpr fun s => (state_deriv a s).continuousAt
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=112)).exists_bound_of_continuousOn
    (show ContinuousOn (fun s => profileState a s - equilibrium a.w) (Icc 0 112)
      from (cy.sub continuous_const).continuousOn)
  let M : ℝ := max B (2/10^10)
  refine ⟨M * exp 14,fun s hs => ?_⟩
  rw [mul_assoc,←exp_add,show (14:ℝ) + -(1/8)*s = -(s-112)/8 by ring]
  rcases le_total s 112 with hu|hu
  · apply ((hB s ⟨hs,hu⟩).trans (le_max_left B _)).trans
    have hn : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
    exact le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr (by linarith))
  · exact (state_error a s).trans ((h.decay s hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))


theorem Front.p_decay {a : Profile} (h : Front a) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → |a.p s| ≤ C * exp (-(1/8)*s) := by
  obtain ⟨C,hC⟩ := h.decay_from_zero
  refine ⟨C,fun s hs => ?_⟩
  have e := (coord _ 1).trans (hC s hs)
  change |a.p s - 0| ≤ _ at e
  rwa [sub_zero] at e

end Matching

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Matching.Front.decay_from_zero
