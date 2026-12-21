import LengthGrowth.TwoEnds.LineInverse

/-! # Weighted physical norms and a common inverse for the true profile and both flat tails -/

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

theorem LineInverse.physical_estimate {M : ArmModel a} (l : LineInverse M η) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : WholeLoad,
      ∃ (hu : MemLp (fun t => Real.exp (η*t) • unshift η (l.P g) t) 2 half)
        (hv : MemLp (fun t => Real.exp (η*t) • unshift η (l.Q g) t) 2 half),
      ∀ t, ‖hu.toLp _‖ + ‖hv.toLp _‖ + Real.exp (η*t) * ‖Real.exp (-η*t) • l.U t g‖ ≤ C * ‖g‖ := by
  obtain ⟨C,p,b⟩ := l.estimate
  refine ⟨C,p,fun g => ?_⟩
  obtain ⟨u,d⟩ := weighted_restriction η (Lp.memLp (l.P g))
  obtain ⟨v,e⟩ := weighted_restriction η (Lp.memLp (l.Q g))
  rw [Lp.toLp_coeFn] at d e
  refine ⟨u,v,fun t => ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,
    show η*t + -η*t = 0 by ring,Real.exp_zero,one_mul]
  exact (add_le_add (add_le_add d e) le_rfl).trans (b g t)

theorem central_solver :
    ∃ (a : Profile) (M : ArmModel a), Matching.Front a ∧ anchoredB a.k = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        Nonempty (LineInverse M η) ∧ ∃ r : Chart evenA η, ∀ t, t ≤ 0 → r.U t = 0 := by
  obtain ⟨a,h,_⟩ := exists_stationary_front
  obtain ⟨M⟩ := arm_model h
  exact ⟨a,M,h,(anchoredB_agrees h.origin.1).trans h.stationary,fun _ e => line_and_ends h M e⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.LineInverse.physical_estimate
#print axioms LengthGrowth.TwoEnds.central_solver
