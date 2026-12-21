import LengthGrowth.TwoEnds.SignedOperator

/-! # Both inequalities with the same rate and constant for unequal signed lengths -/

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

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

variable {d : LowJet} {g : H}

theorem estimates (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 < R → ∀ m l, R/2 ≤ m → R/2 ≤ l →
      jointCost a m l ≤ C * Real.exp (-(1/512)*R) ∧
      ∀ v : ℝ → ℝ, ContDiff ℝ 2 v →
        Real.sqrt (segmentCost m l (signedDiff a m l v)) ≤
          C * Real.exp (-(1/512)*R) * segmentH2 m l v := by
  obtain ⟨B,b,p⟩ := signed_residual h
  obtain ⟨D,d,q⟩ := signed_operator h
  refine ⟨max B D,b.trans_le (le_max_left _ _),fun R hR m l u v => ?_⟩
  refine ⟨(p R hR.le m l u v).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),fun f k => ?_⟩
  exact (q R hR m l u v f k).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (Real.sqrt_nonneg _))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.estimates
