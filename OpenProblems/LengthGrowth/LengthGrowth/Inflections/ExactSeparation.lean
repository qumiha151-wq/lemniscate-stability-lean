import LengthGrowth.Inflections.WeightOrder

/-! # Transfer to the exact shooting family with a fixed strict margin -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

theorem tube_small {t : ℝ} (h : t ∈ Icc 0 π) :
    tube Data.colA Data.colB Data.radius t ≤ 1/1000 := by
  have v : spread Data.colA Data.colB t ≤ 32 := by
    have u := spread_sq Data.colA Data.colB t
    nlinarith only [u,Data.sound.left.mass t,Data.sound.right.mass t]
  unfold tube shot
  linarith only [v,(Data.sound.bounds h).2]

theorem true_weight {u : FourVec} {t : ℝ}
    (h : ‖u - values Data.core t‖ ≤ 1/1000) :
    1/4 < draw alpha t * u 1 + draw beta t * u 0 := by
  have d (i : Fin 4) (x : ℝ) (v : |x| ≤ 8) :
      -8/1000 ≤ x*(u i-values Data.core t i) := by
    have e := (norm_le_pi_norm (u - values Data.core t) i).trans h
    rw [Real.norm_eq_abs,Pi.sub_apply] at e
    have b := mul_le_mul v e (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at b
    linarith only [(abs_le.mp b).1]
  have a : -8/1000 ≤ draw alpha t*(u 1-draw Data.core.p t) :=
    d 1 _ (alpha_light.bound t)
  have b : -8/1000 ≤ draw beta t*(u 0-draw Data.core.k t) :=
    d 0 _ (beta_light.bound t)
  linarith only [a,b,weight_estimate t]

def selectedFlight (v : Param) := flight Data.core Data.colA Data.colB v

theorem separated {v : Param} (hv : ‖v‖ ≤ shot) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 48) :
    ∃ t ∈ Icc (0:ℝ) π, Barrier.clock t = s ∧
      1/4 < draw alpha t * selectedFlight v s 1 + draw beta t * selectedFlight v s 0 := by
  obtain ⟨t,i,rfl⟩ := clock_covers hs
  have h := Data.sound.offset_size (flight_true _ _ _ v) hv i
  exact ⟨t,i,rfl,true_weight (h.trans (tube_small i))⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.tube_small
#print axioms LengthGrowth.Inflections.true_weight
#print axioms LengthGrowth.Inflections.separated
