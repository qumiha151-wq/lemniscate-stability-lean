import LengthGrowth.TwoEnds.TruncationState

/-! # A single exponentially small change of state on the full interval -/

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

theorem state_change (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → ∀ x ∈ Icc 0 A,
      ‖sample (truncated a A) x - sample a.k x‖ ≤ C * fast A := by
  obtain ⟨D,d,p⟩ := truncated_drift h
  obtain ⟨B,b,k⟩ := truncated_jet_compare h
  refine ⟨(D+B)*128,by positivity,fun A hA x hx => ?_⟩
  have h₀ : 0 ≤ A := zero_le_one.trans hA
  have hp := fast_pos A
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,sample,sample]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (absorb A) (by positivity))
  split_ifs
  · rw [h.G_formula,← mul_assoc]
    exact (p A hA x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b.le) (by positivity)) (Real.exp_pos _).le)
  · refine (k A hA i.val (by omega) x hx.1).2.2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left d.le).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
      (Real.exp_pos _).le

theorem state_ball (h : Matching.Front a) :
    ∃ R : ℝ, limitState a.w ∈ Metric.closedBall (0 : Fin 4 → ℝ) R ∧
      (∀ x, 0 ≤ x → sample a.k x ∈ Metric.closedBall 0 R) ∧
      ∀ A, 1 ≤ A → ∀ x ∈ Icc 0 A, sample (truncated a A) x ∈ Metric.closedBall 0 R := by
  obtain ⟨C,c,u⟩ := state_change h
  obtain ⟨B,b,v⟩ := state_far h
  let R := ‖limitState a.w‖ + B + C
  have k (x : ℝ) (hx : 0 ≤ x) : ‖sample a.k x‖ ≤ ‖limitState a.w‖ + B := by
    have d := (v x hx).trans (mul_le_of_le_one_right b.le (Real.exp_le_one_iff.mpr (by linarith)))
    linarith [norm_le_norm_sub_add (sample a.k x) (limitState a.w)]
  simp only [Metric.mem_closedBall,dist_zero_right]
  refine ⟨R,by unfold R; linarith,fun x hx => (k x hx).trans (le_add_of_nonneg_right c.le),
    fun A hA x hx => ?_⟩
  have d := (u A hA x hx).trans (mul_le_of_le_one_right c.le
    ((fast_le (by linarith)).trans (damp_one (by linarith))))
  unfold R
  linarith [norm_le_norm_sub_add (sample (truncated a A) x) (sample a.k x),k x hx.1]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.state_change
#print axioms LengthGrowth.TwoEnds.Cut.state_ball
