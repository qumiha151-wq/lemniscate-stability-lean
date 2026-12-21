import LengthGrowth.TwoEnds.ConstrainedFlow

/-! # Equation (6) for the actual two-ended operator, uniformly in the admissible turning range -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {P Q : Loads → PairFields → Prop}

theorem uniform_at_length (u : UniformConstrained a η (TruncatedLaw a)) :
    ∃ L C : ℝ, 10 ≤ L ∧ 0 ≤ C ∧
      ∀ R, L ≤ R → ∀ n : ℤ, |(n:ℝ)*π| ≤ R → AtLength a n R η C := by
  obtain ⟨A,C,b,c,r⟩ := u
  refine ⟨2*A,C*2,by linarith,by positivity,fun R h n e => ?_⟩
  obtain ⟨⟨m₀,m₁⟩,⟨l₀,_⟩,_⟩ := reference_ends e
  obtain ⟨U⟩ := r (plusEnd n R) (minusEnd n R) (by linarith) (by linarith) (by linarith) n
  exact at_length U c e (by linarith)

/-- The same weight, lower length threshold and bound work for all admissible turns.
The conclusion gives both the manuscript bound and its stronger length-scaled version. -/
theorem equation_six (h : Matching.Front a) {σ : ℝ} (p : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η < min (1/8) (σ * a.w / 2) ∧
      ∃ L C : ℝ, 10 ≤ L ∧ 0 ≤ C ∧
        ∀ R, L ≤ R → ∀ n : ℤ, |(n:ℝ)*π| ≤ R → AtLength a n R η C := by
  have hw : 0 < a.w := by linarith [h.freq.1]
  obtain ⟨η,r,s,k,u⟩ := exact_constrained h (by positivity : 0 < σ*a.w/2)
  exact ⟨η,r,lt_min k s,uniform_at_length u⟩

theorem all_turns_linear :
    ∃ (a : Profile) (η L C : ℝ), Matching.Front a ∧ Clear a ∧
      0 < η ∧ η < min (1/8) ((1/512)*a.w/2) ∧ 10 ≤ L ∧ 0 ≤ C ∧
      ∀ R, L ≤ R → ∀ n : ℤ, |(n:ℝ)*π| ≤ R → AtLength a n R η C := by
  obtain ⟨a,h,k⟩ := clear_profile
  obtain ⟨η,r,s,L,C,b,c,u⟩ := equation_six h (by norm_num : (0:ℝ) < 1/512)
  exact ⟨a,η,L,C,h,k,r,s,b,c,u⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.uniform_at_length
#print axioms LengthGrowth.TwoEnds.Closing.equation_six
#print axioms LengthGrowth.TwoEnds.Closing.all_turns_linear
