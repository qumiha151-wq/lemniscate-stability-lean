import SolitonClassification.OneTurn.Rigidity

/-! # Quantitative loss on the full one-turn band -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Physical Minimum

theorem near_of_loss (C : ClosedUnitFrenetCurve)
    (h : 4000*loss C ≤ (C.period*bending C)^3) : near (k C) (a C) := by
  rw [←defect_scale,←bending_scale,defect,av_def,av_def,←rsq] at h
  apply le_of_mul_le_mul_right _ (pow_pos tp 6)
  linarith only [h]

/-- The scale-invariant loss stays uniformly positive on the whole band.
The bound is for general curves and both signs of the single turn. -/
theorem cubic_loss (C : ClosedUnitFrenetCurve) {n : ℤ} (hn : n=1 ∨ n= -1)
    (h : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau)
    (lo : 36*π ≤ C.period*bending C) (hi : C.period*bending C ≤ 16*π^2) :
    (C.period*bending C)^3 < 4000*loss C := by
  have nc : (n:ℝ)=1 ∨ (n:ℝ)= -1 := by rcases hn with rfl|rfl <;> norm_num
  rw [←bending_scale] at lo hi
  exact lt_of_not_ge fun e =>
    exclude_near_signed nc (lift_integer C n h) (normalized C) lo hi (near_of_loss C e)

theorem comparison {U P : ℝ} (hp : 0 ≤ P) (h : 2*P ≤ U) :
    8*P^2*(U-P) ≤ U^3 := by
  have y := sub_nonneg.mpr h
  have j : 0 ≤ U^2+2*P*U-4*P^2 := by
    linarith only [sq_nonneg U,mul_nonneg hp y]
  linarith only [mul_nonneg y j]

/-- The normalization matches the dissipation used for the excess
of length times bending over the circle value. -/
theorem excess_loss (C : ClosedUnitFrenetCurve) {n : ℤ} (hn : n=1 ∨ n= -1)
    (h : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau)
    (lo : 36*π ≤ C.period*bending C) (hi : C.period*bending C ≤ 16*π^2) :
    tau^4/1000*(C.period*bending C-tau^2) <
      C.period^4*(C.period*square C-bending C/2*work C) := by
  have l : 2*tau^2 ≤ 36*π := by
    have i := tu
    unfold tau at i ⊢
    nlinarith only [i,pi_pos]
  have a := comparison (sq_nonneg tau) (l.trans lo)
  have b := cubic_loss C hn h lo hi
  unfold loss at b
  linarith only [a,b]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.near_of_loss
#print axioms ClosedSimilarity.OneTurn.cubic_loss
#print axioms ClosedSimilarity.OneTurn.excess_loss
