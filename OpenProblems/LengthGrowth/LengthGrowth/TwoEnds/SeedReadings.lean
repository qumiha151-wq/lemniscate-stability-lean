import LengthGrowth.TwoEnds.SignedClosure
import LengthGrowth.Inflections.DoubleCut

/-! # Separating the two halves of the asymmetric truncation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

theorem readings_congr (i : 0 ≤ L) (e : EqOn f g (Icc 0 L)) :
    readings L f = readings L g := by
  rw [← uIcc_of_le i] at e
  refine Prod.ext (intervalIntegral.integral_congr e) ?_
  apply intervalIntegral.integral_congr
  intro x j
  exact congrArg cos (intervalIntegral.integral_congr
    (e.mono (uIcc_subset_uIcc j right_mem_uIcc)))

theorem required_congr (i : 0 ≤ M) (e : EqOn f g (Icc (-M) 0)) :
    required n M f = required n M g := by
  have r : readings M (back f) = readings M (back g) := by
    apply readings_congr i
    intro x j
    simp only [back,e (show -x ∈ Icc (-M) 0 from ⟨neg_le_neg j.2,neg_nonpos.mpr j.1⟩)]
  rw [readings,readings,Prod.mk.injEq] at r
  rw [required,required,bend_back,bend_back,position_back,position_back,r.1,r.2]

theorem right_cut (a : Profile) (M L : ℝ) :
    EqOn (joinedCut a M L) (truncated a L) (Icc 0 L) := by
  intro x j
  simp [joinedCut,j.1]

theorem left_cut (ha : Matching.Front a) (m : 1 ≤ M) (p : 1 ≤ L) :
    EqOn (back (joinedCut a M L)) (truncated a M) (Icc 0 M) := by
  intro x j
  rcases j.1.eq_or_lt with h|h
  · subst x
    simp [back,joinedCut,truncated,ha.origin.1,core_one p (by linarith : 0 ≤ L/8),
        core_one m (by linarith : 0 ≤ M/8)]
  simp [back,joinedCut,not_le.mpr h]

theorem seed_readings (ha : Matching.Front a) (m : 1 ≤ M) (l : 1 ≤ L) (n : ℤ) :
    deficit n M L (joinedCut a M L) =
      (bend M (truncated a M) + n*π - bend L (truncated a L),
       -cos (n*π)*position M (truncated a M) - position L (truncated a L)) := by
  have j := readings_congr (zero_le_one.trans m) (left_cut ha m l)
  rw [readings,readings,Prod.mk.injEq] at j
  rw [deficit,readings_congr (zero_le_one.trans l) (right_cut a M L),required,bend_back,
    position_back,j.1,j.2,readings]
  ext <;> simp

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.readings_congr
#print axioms LengthGrowth.TwoEnds.required_congr
#print axioms LengthGrowth.TwoEnds.seed_readings
