import LengthGrowth.TwoEnds.IntervalData

/-! # The one-sided inequality in physical L² and H² integral norms -/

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

def discrepancy (a : Profile) (A : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  anchoredLinear (truncated a A) v x - anchoredLinear a.k v x

theorem arm_difference (h : Matching.Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, 1 < A → ∀ v : ℝ → ℝ, ContDiff ℝ 2 v →
      IntervalIntegrable (fun x => (discrepancy a A v x)^2) volume 0 A ∧
      Real.sqrt (squareCost A (discrepancy a A v)) ≤ C * damp A * sobolev A v := by
  obtain ⟨C,b,r⟩ := linearized_estimate h
  refine ⟨C,b,fun A hA v hv => ?_⟩
  obtain ⟨T,n,k⟩ := r A hA.le
  obtain ⟨d,j,z⟩ := represent hv hA
  have e : OnArm A (T d) (discrepancy a A v) := k d v j
  obtain ⟨i,f⟩ := e.cost (zero_le_one.trans hA.le)
  refine ⟨i,(Real.sqrt_le_sqrt f).trans ?_⟩
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (n d).trans (mul_le_mul_of_nonneg_left z (mul_nonneg b (damp_pos A).le))

theorem Agree.linear (p : Agree u v) (y : ℝ → ℝ) (hs : 0 ≤ s) :
    anchoredLinear u y s = anchoredLinear v y s := by
  have e := p s hs
  have b := p 0 le_rfl
  have j : G u s = G v s := by
    have q := p.drift hs
    rw [anchoredG,anchoredG,b.eq_of_nhds,b.deriv_eq] at q
    exact add_right_cancel q
  have k : Quarter.variation u y s = Quarter.variation v y s := by
    unfold Quarter.variation
    rw [e.eq_of_nhds,e.deriv_eq]
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro r hr
    dsimp only
    rw [(p r hr.1).eq_of_nhds,(p r hr.1).deriv.deriv_eq]
  unfold anchoredLinear linearized
  rw [k,j,e.eq_of_nhds,e.deriv_eq,e.deriv.deriv_eq,b.eq_of_nhds,b.deriv_eq]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.arm_difference
#print axioms LengthGrowth.TwoEnds.Cut.Agree.linear
