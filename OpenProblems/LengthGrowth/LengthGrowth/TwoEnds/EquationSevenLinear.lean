import LengthGrowth.TwoEnds.FieldSolution

/-! # All three equations on the left of (7) have a common bounded linear right inverse -/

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

def UniformSolve (a : Profile) (η : ℝ) : Prop :=
  ∃ L C : ℝ, 10 ≤ L ∧ 1 ≤ C ∧ ∀ R, L ≤ R → ∀ l m,
    l ∈ Icc (R/2) (2*R) → m ∈ Icc (R/2) (2*R) → ∀ n : ℤ,
      Nonempty (LinearSolve a n R l m η C)

theorem uniform_solve (h : Matching.Front a) (k : 0 < η)
    (u : UniformConstrained a η (TruncatedLaw a)) : UniformSolve a η := by
  obtain ⟨N,C,j,c,r⟩ := u
  obtain ⟨B,b,q⟩ := gamma_pairs h k
  refine ⟨2*N,budget C B,by linarith,budget_pos c b,fun R e l m pl pm n => ?_⟩
  have r₀ : 1 ≤ R := by linarith
  have h₁ : N ≤ l := by linarith [pl.1]
  have h₂ : N ≤ m := by linarith [pm.1]
  have hl : 1 ≤ l := by linarith
  have hm : 1 ≤ m := by linarith
  obtain ⟨U⟩ := r l m h₁ h₂ (by linarith [pl.1,pm.2]) n
  obtain ⟨V⟩ := q R r₀ l m ⟨hl,pl.2⟩ ⟨hm,pm.2⟩
  exact linear_solve U V r₀ hl c b

theorem equation_seven_linear (h : Matching.Front a) {σ : ℝ} (p : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η < min (1/8) (σ*a.w/2) ∧ UniformSolve a η := by
  have hw : 0 < a.w := by linarith [h.freq.1]
  obtain ⟨η,r,s,b,u⟩ := exact_constrained h (by positivity : 0 < σ*a.w/2)
  exact ⟨η,r,lt_min b s,uniform_solve h r u⟩

theorem all_turns_system :
    ∃ (a : Profile) (η L C : ℝ), Matching.Front a ∧ Clear a ∧
      0 < η ∧ η < min (1/8) ((1/512)*a.w/2) ∧ 10 ≤ L ∧ 1 ≤ C ∧
      ∀ R, L ≤ R → ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        Nonempty (LinearSolve a n R (plusEnd n R) (minusEnd n R) η C) := by
  obtain ⟨a,h,k⟩ := clear_profile
  obtain ⟨η,r,s,L,C,b,c,u⟩ := equation_seven_linear h (by norm_num : (0:ℝ) < 1/512)
  refine ⟨a,η,L,C,h,k,r,s,b,c,fun R j n e => ?_⟩
  obtain ⟨⟨m,f⟩,⟨l,g⟩,_⟩ := reference_ends e
  exact u R j _ _ ⟨l,by linarith⟩ ⟨m,by linarith⟩ n

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.uniform_solve
#print axioms LengthGrowth.TwoEnds.Motion.equation_seven_linear
#print axioms LengthGrowth.TwoEnds.Motion.all_turns_system
