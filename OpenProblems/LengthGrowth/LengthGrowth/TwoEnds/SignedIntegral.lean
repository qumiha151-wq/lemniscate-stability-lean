import LengthGrowth.TwoEnds.SignedMotion

/-! # An exact split of the L² error across the two outward coordinates -/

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

def errorSquare (a : Profile) (m l : ℝ) := ∫ x in (-m)..l, (lineError a m l x)^2

theorem signed_square (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    IntervalIntegrable (fun x => (lineError a m l x)^2) volume (-m) l ∧
    errorSquare a m l = squareCost m (remainder a m) + squareCost l (remainder a l) := by
  let f := fun x => (lineError a m l x)^2
  let g := fun x => (remainder a m x)^2
  let k := fun x => (remainder a l x)^2
  have n : EqOn (fun x => g (-x)) f (uIcc (-m) 0) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    have e := line_left h hm hl (neg_nonneg.mpr hx.2)
    rw [neg_neg] at e
    simp only [g,f,e,neg_sq]
  have p : EqOn k f (uIcc 0 l) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    exact congrArg (fun y => y^2) (line_right h hm hl hx.1).symm
  have cn : Continuous g := (remainder_cont h hm).pow 2
  have cp : Continuous k := (remainder_cont h hl).pow 2
  have i : IntervalIntegrable f volume (-m) 0 :=
    IntervalIntegrable.congr (n.mono uIoc_subset_uIcc)
      ((cn.comp continuous_id.neg).intervalIntegrable _ _)
  have j : IntervalIntegrable f volume 0 l :=
    IntervalIntegrable.congr (p.mono uIoc_subset_uIcc) (cp.intervalIntegrable _ _)
  refine ⟨i.trans j,?_⟩
  change (∫ x in (-m)..l, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals i j,
    ← intervalIntegral.integral_congr n,← intervalIntegral.integral_congr p,
    intervalIntegral.integral_comp_neg g,neg_zero,neg_neg]
  rfl

theorem root_subadd {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) :
    Real.sqrt (u+v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [Real.sqrt_le_iff,add_sq,Real.sq_sqrt p,Real.sq_sqrt q]
  exact ⟨by positivity,by linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]⟩

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.signed_square
