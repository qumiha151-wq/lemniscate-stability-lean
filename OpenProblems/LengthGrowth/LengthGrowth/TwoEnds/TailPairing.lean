import LengthGrowth.TwoEnds.RateIntegral

/-! # Represent the displacement and remaining distance by L² pairings -/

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

variable {p q : Speed}

theorem tail_pairing (k : 0 < η) (p : Speed) (ht : 0 ≤ t) :
    inner ℝ (tail k t) p = ∫ s in Ioi t, velocity η p s := by
  rw [L2.inner_def]
  have h : (∫ s in Ioi t, velocity η p s) = ∫ s in Ioi t, velocity η p s ∂half := by
    unfold half
    rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht)]
  rw [h,← integral_indicator (μ := half) (s := Ioi t) measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [tail_ae k t] with s hs
  rw [Real.inner_apply,hs]
  by_cases b : s ∈ Ioi t
  · rw [indicator_of_mem b,indicator_of_mem b]
    rfl
  · rw [indicator_of_notMem b,indicator_of_notMem b,zero_mul]

theorem remaining (k : 0 < η) (p : Speed) (ht : 0 ≤ t) :
    finalPosition η p - position η p t = inner ℝ (tail k t) p := by
  rw [tail_pairing k p ht,position,max_eq_left ht,intervalIntegral.integral_of_le ht]
  have h : IntegrableOn (velocity η p) (Ioi 0) volume := velocity_mem k p
  have e := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := t))
    measurableSet_Ioi (h.mono_set fun _ hx => hx.1) (h.mono_set (Ioi_subset_Ioi ht))
  rw [Ioc_union_Ioi_eq_Ioi ht] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem position_eq (k : 0 < η) (p : Speed) (t : ℝ) :
    position η p t = inner ℝ (tail k 0 - tail k (max t 0)) p := by
  rw [inner_sub_left,tail_pairing k p le_rfl,← remaining k p (le_max_right t 0)]
  change position η p t = finalPosition η p - _
  rw [sub_sub_cancel,position,position,max_assoc,max_self]

theorem remaining_bound (k : 0 < η) (p : Speed) (ht : 0 ≤ t) :
    |finalPosition η p - position η p t| ≤ fade η t / sqrt η * ‖p‖ := by
  rw [remaining k p ht,← Real.norm_eq_abs,← tail_norm k ht]
  exact norm_inner_le_norm _ _

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.tail_pairing
#print axioms LengthGrowth.TwoEnds.Motion.position_eq
#print axioms LengthGrowth.TwoEnds.Motion.remaining_bound
