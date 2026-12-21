import LengthGrowth.TwoEnds.MovingIntegral

/-! # Square-root length bound for the full endpoint functional including its contact term -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

structure GammaFamily (a : Profile) (L : ℝ → ℝ) (C : ℝ) where
  T : ℝ → LowJet →L[ℂ] ℂ
  path : ∀ d, Continuous (fun t => T t d)
  bound : ∀ t, ‖T t‖ ≤ C * sqrt (L t)
  formula : ∀ t d, T t d = gamma a (L t) d

theorem gamma_family (h : Matching.Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ → ℝ, Continuous L → (∀ t, 1 ≤ L t) →
      Nonempty (GammaFamily a L C) := by
  obtain ⟨B,k,q⟩ := integrand_bound h
  let F : LowJet →L[ℂ] ℂ := (a.p 0 : ℂ) • tag
  refine ⟨‖F‖+2*B,by positivity,fun L c b => ?_⟩
  obtain ⟨U⟩ := q 1 le_rfl L c b
  obtain ⟨V,p,r,e⟩ := integral_row c b U
  refine ⟨fun t => F+(2:ℂ) • V t,?_,?_,?_⟩
  · intro d
    exact continuous_const.add ((continuous_const (y := (2:ℂ))).smul (p d))
  · intro t
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (2:ℂ) (V t),Complex.norm_ofNat,add_mul]
    have d := r t
    rw [level,mul_one] at d
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_sqrt.mpr (b t)))
      ((mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  intro t d
  change (a.p 0 : ℂ) * tag d + 2 * (V t d) = gamma a (L t) d
  rw [e,gamma]

theorem gamma_bound (h : Matching.Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, 1 ≤ l → ∀ d, ‖gamma a l d‖ ≤ C * sqrt l * ‖d‖ := by
  obtain ⟨C,b,q⟩ := gamma_family h
  refine ⟨C,b,fun l hl d => ?_⟩
  obtain ⟨G⟩ := q (fun _ => l) continuous_const (fun _ => hl)
  rw [← G.formula 0 d]
  exact (G.T 0).le_of_opNorm_le (G.bound 0) d

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.gamma_family
#print axioms LengthGrowth.TwoEnds.Motion.gamma_bound
