import LengthGrowth.TwoEnds.OrthogonalCost

/-! # The second inequality of equation (3) in the original signed coordinates -/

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

theorem signed_operator (h : Matching.Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 < R → ∀ m l, R/2 ≤ m → R/2 ≤ l →
      ∀ v : ℝ → ℝ, ContDiff ℝ 2 v →
      IntervalIntegrable (fun x => (signedDiff a m l v x)^2) volume (-m) l ∧
      Real.sqrt (segmentCost m l (signedDiff a m l v)) ≤
        C * Real.exp (-(1/512)*R) * segmentH2 m l v := by
  obtain ⟨C,b,r⟩ := arm_difference h
  refine ⟨C,b,fun R hR m l k j v hv => ?_⟩
  have hm : 1 < m := by linarith
  have hl : 1 < l := by linarith
  have i := zero_le_one.trans hm.le
  have o := zero_le_one.trans hl.le
  have w : ContDiff ℝ 2 (reverseV v) := hv.comp contDiff_neg
  obtain ⟨p,n⟩ := r m hm (reverseV v) w
  obtain ⟨q,s⟩ := r l hl v hv
  obtain ⟨u,e⟩ := split_cost (u := signedDiff a m l v) i o p q
    (fun _ hx => congrArg (fun z => z^2) (signed_neg h hm.le hl.le v hx))
    (fun _ hx => congrArg (fun z => z^2) (signed_pos h hm.le hl.le v hx))
  refine ⟨u,?_⟩
  rw [e,split_sobolev i o hv]
  apply sum_estimate (by positivity) (square_nonneg i _) (square_nonneg o _)
  · exact n.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) b) (Real.sqrt_nonneg _))
  · exact s.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) b) (Real.sqrt_nonneg _))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.signed_operator
