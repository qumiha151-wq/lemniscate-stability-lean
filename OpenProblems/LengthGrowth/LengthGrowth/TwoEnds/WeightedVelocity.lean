import LengthGrowth.TwoEnds.GammaFamily
import LengthGrowth.ActualFlow.ReadSpeed

/-! # A time weight that absorbs the square root of the moving length -/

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

def fade (η t : ℝ) := exp (-(η/2) * max t 0)

theorem fade_cont (η : ℝ) : Continuous (fade η) := by unfold fade; fun_prop

theorem fade_pos (η t : ℝ) : 0 < fade η t := exp_pos _

theorem fade_le (k : 0 < η) (t : ℝ) : fade η t ≤ 1 := by
  unfold fade
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _))

theorem fade_length (hl : 1 ≤ l) (hw : 0 < w) (k : 0 < η) (t : ℝ) :
    fade η t * sqrt (lengthAt l w t) ≤ (3+w/(η/2))*sqrt l := by
  have b := ReadFamily.speed_weight hw (show 0 < η/2 by positivity)
    hl (le_max_right t 0) zero_le_one
  rw [one_mul,mul_one,show lengthAt l w (max t 0) = lengthAt l w t by simp [lengthAt]] at b
  change (sqrt (lengthAt l w t)+2)*fade η t ≤ _ at b
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    (fade_pos η t).le).trans b

def unitCost (w η C : ℝ) := C * (3 + w/(η/2))

structure WeightedGamma (a : Profile) (l η C : ℝ) where
  T : ℝ → LowJet →L[ℂ] ℂ
  path : ∀ d, Continuous (fun t => T t d)
  bound : ∀ t, ‖T t‖ ≤ C * sqrt l
  formula : ∀ t d, T t d = (fade η t : ℂ) * gamma a (lengthAt l a.w t) d

theorem weighted_gamma (h : Matching.Front a) (k : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l, 1 ≤ l → Nonempty (WeightedGamma a l η B) := by
  have hw : 0 < a.w := by linarith [h.freq.1]
  obtain ⟨C,c,q⟩ := gamma_family h
  refine ⟨unitCost a.w η C,by unfold unitCost; positivity,fun l hl => ?_⟩
  obtain ⟨V⟩ := q _ (length_cont l a.w) (fun t => hl.trans (length_min hw.le l t))
  refine ⟨fun t => (fade η t : ℂ) • V.T t,fun d =>
    (Complex.continuous_ofReal.comp (fade_cont η)).smul (V.path d),?_,?_⟩
  · intro t
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fade_pos _ _)]
    refine (mul_le_mul_of_nonneg_left (V.bound t) (fade_pos _ _).le).trans ?_
    rw [mul_left_comm,unitCost,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (fade_length hl hw k t) c
  intro t d
  change (fade η t : ℂ) * V.T t d = _
  rw [V.formula]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.fade_length
#print axioms LengthGrowth.TwoEnds.Motion.weighted_gamma
