import LengthGrowth.TwoEnds.TailRates
import LengthGrowth.ActualFlow.ScaleJoint

/-! # One four-dimensional state for all local coefficients in the linearization -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

def sample (u : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  fun i => if i.val = 3 then G u x else iteratedDeriv i.val u x

def limitState (w : ℝ) : Fin 4 → ℝ := ![1,0,0,-w]

theorem sample_entries (u : ℝ → ℝ) (x : ℝ) :
    sample u x 0 = u x ∧ sample u x 1 = deriv u x ∧
    sample u x 2 = deriv (deriv u) x ∧ sample u x 3 = G u x := by
  simp [sample,iteratedDeriv_succ]

theorem sample_cont (a : Profile) (hc : Continuous L) (hp : ∀ t, 1 ≤ L t) :
    Continuous (fun p : ℝ × ℝ => sample (truncated a (L p.1)) p.2) := by
  apply continuous_pi
  intro i
  unfold sample
  split_ifs
  · exact truncated_G_cont a hc hp
  · exact truncated_jet_cont a hc hp i.val

theorem state_far (h : Matching.Front a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x →
      ‖sample a.k x - limitState a.w‖ ≤ B * Real.exp (-(1/8)*x) := by
  obtain ⟨C,k⟩ := h.exponential_jet 2
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  have e := (k x hx).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  simp at e
  fin_cases i <;> simp [sample,limitState,h.G_formula,sub_neg_eq_add] <;>
    linarith [abs_nonneg (a.k x - 1),abs_nonneg (a.G x + a.w),
      abs_nonneg (deriv a.k x),abs_nonneg (iteratedDeriv 2 a.k x)]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.sample_cont
#print axioms LengthGrowth.TwoEnds.Cut.state_far
