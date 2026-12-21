import LengthGrowth.TwoEnds.SignedNorm

/-! # No doubling of the operator constant when the two squared estimates are added -/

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

theorem sobolev_square (hp : 0 ≤ A) (u : ℝ → ℝ) :
    sobolev A u ^ 2 = squareCost A u + squareCost A (deriv u) + squareCost A (deriv (deriv u)) :=
  Real.sq_sqrt (add_nonneg (add_nonneg (square_nonneg hp _) (square_nonneg hp _))
    (square_nonneg hp _))

theorem split_sobolev (hm : 0 ≤ m) (hl : 0 ≤ l) (h : ContDiff ℝ 2 v) :
    segmentH2 m l v = Real.sqrt ((sobolev m (reverseV v))^2 + (sobolev l v)^2) := by
  have j : ContDiff ℝ 1 (deriv v) := (show ContDiff ℝ (1+1) v from h.of_le (by norm_num)).deriv'
  have k := (contDiff_one_iff_deriv.mp j).2
  have e : squareCost m (reverseK (deriv v)) = squareCost m (reverseV (deriv v)) := by
    simp only [squareCost,reverseK,reverseV,neg_sq]
  rw [segmentH2,split_continuous hm hl h.continuous,split_continuous hm hl j.continuous,
    split_continuous hm hl k,sobolev_square hm,sobolev_square hl,reverse_second,
    reverse_first,e]
  congr 1
  ring

theorem sum_estimate {B M N G H : ℝ} (b : 0 ≤ B) (e : 0 ≤ M) (f : 0 ≤ N)
    (p : Real.sqrt M ≤ B*G) (q : Real.sqrt N ≤ B*H) :
    Real.sqrt (M+N) ≤ B * Real.sqrt (G^2+H^2) := by
  have i := pow_le_pow_left₀ (Real.sqrt_nonneg _) p 2
  have j := pow_le_pow_left₀ (Real.sqrt_nonneg _) q 2
  rw [Real.sq_sqrt e,mul_pow] at i
  rw [Real.sq_sqrt f,mul_pow] at j
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity),mul_add]
  exact ⟨by positivity,add_le_add i j⟩

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.split_sobolev
#print axioms LengthGrowth.TwoEnds.Cut.sum_estimate
