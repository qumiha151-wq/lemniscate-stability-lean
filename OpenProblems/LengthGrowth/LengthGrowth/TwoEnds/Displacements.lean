import LengthGrowth.TwoEnds.PositionSharp

/-! # The two zero-initial displacements and their limiting offsets -/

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

def shiftBy (η : ℝ) (b : Speeds) (t : ℝ) : Targets :=
  (position η b.1 t,position η b.2 t)

def limitOf (η : ℝ) (b : Speeds) : Targets :=
  (finalPosition η b.1,finalPosition η b.2)

theorem shift_zero (η : ℝ) (b : Speeds) : shiftBy η b 0 = 0 := by
  rw [shiftBy,position_zero,position_zero]
  rfl

theorem shift_cont (k : 0 < η) (b : Speeds) : Continuous (shiftBy η b) :=
  (position_cont k b.1).prodMk (position_cont k b.2)

theorem shift_limit (k : 0 < η) (b : Speeds) :
    Tendsto (shiftBy η b) atTop (𝓝 (limitOf η b)) :=
  (position_tendsto k b.1).prodMk_nhds (position_tendsto k b.2)

theorem shift_size (k : 0 < η) (b : Speeds) (t : ℝ) :
    ‖shiftBy η b t‖ ≤ (sqrt η)⁻¹ * ‖b‖ := by
  rw [shiftBy,Prod.norm_def]
  exact max_le ((position_bound k b.1 t).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le b) (by positivity)))
    ((position_bound k b.2 t).trans (mul_le_mul_of_nonneg_left (norm_snd_le b) (by positivity)))

theorem shift_difference (k : 0 < η) (b c : Speeds) (t : ℝ) :
    ‖shiftBy η b t - shiftBy η c t‖ ≤ (sqrt η)⁻¹ * ‖b-c‖ := by
  have h := shift_size k (b-c) t
  simp only [shiftBy,Prod.fst_sub,Prod.snd_sub,← integrate_apply k,map_sub,
    BoundedContinuousFunction.sub_apply] at h ⊢
  exact h

theorem shift_remaining (k : 0 < η) (b : Speeds) (ht : 0 ≤ t) :
    ‖limitOf η b - shiftBy η b t‖ ≤ fade η t / sqrt η * ‖b‖ := by
  have m := (fade_pos η t).le
  simp only [limitOf,shiftBy,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  exact max_le ((remaining_bound k b.1 ht).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    ((remaining_bound k b.2 ht).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.shift_zero
#print axioms LengthGrowth.TwoEnds.Motion.shift_cont
#print axioms LengthGrowth.TwoEnds.Motion.shift_limit
#print axioms LengthGrowth.TwoEnds.Motion.shift_difference
#print axioms LengthGrowth.TwoEnds.Motion.shift_remaining
